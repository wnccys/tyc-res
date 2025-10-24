///
/// Implementation of a basic Type-Constraint Solver using a proposition way manner;
/// !!
/// 
/// The code resolves types for unbound new-created typed variables, making it's type relationship / resolution dynamic;
/// Like, if a variable 'a' was created (Unassigned type) and another 'b' variable is created after it,
/// if I init (assign a value) to 'b' before 'a' but 'b' is of the same type as 'a' (Unassigned),
/// 'a' is dynamically resolved to bind with b, resulting on a type bound-check;
/// 
/// That's basically what strong-typed compilers does;
/// 

use std::fmt::{self, Debug};

pub type VarId = u32;

#[derive(Clone, PartialEq, Eq)]
pub enum Type {
    // Unknown var, like ?T
    // The u32 is its ID, which is an *index* into our table;
    Variable(VarId),

    // Concrete known type;
    Concrete(String),

    // composite type, like 'Vec<i32>';
    Struct(String, Vec<Type>)
}

impl Debug for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Variable(id) => write!(f, "?T{}", id),
            Type::Concrete(s) => write!(f, "{}", s),
            Type::Struct(name, params) => {
                write!(f, "{}<", name)?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 { write!(f, ", ")?; }
                    write!(f, "{:?}", p)?;
                }
                write!(f, ">")
            }
        }
    }
}

#[derive(Clone)]
struct VarEntry {
    // The "parent" pointer;
    // In a root node, `parent == my_var_id`;
    // In a non-root node, this points *up* the tree;
    parent: VarId,

    // The "value" of this set.
    // This is `None` if the set is still unbound (e.g., just ?T).
    // This is `Some(Type)` if the set is bound (e.g., ?T = i32).
    // This value *only matters on the root node* (the set main node);
    binding: Option<Type>,

    // The "rank" (or depth) of the tree.
    // This is used for the "Union by Rank" optimization;
    // TODO set explanation of where and how it is set
    rank: u32,
}

// Internal state debugger;
impl Debug for VarEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Entry {{ parent: {}, rank: {}, binding: {:?} }}", 
            self.parent, self.rank, self.binding)
    }
}

// The main "worksheet" for solving type algebra.
pub struct InferenceContext {
    // The `Vec` *is* the Union-Find store;
    // The index `i` corresponds to the variable `?T_i`;
    // `table[i]` holds the entry for that variable;
    table: Vec<VarEntry>,
}

impl InferenceContext {
    pub fn new() -> Self {
        InferenceContext { table: Vec::new() }
    }

    // Creates a new, unbound type variable (e.g., ?T)
    pub fn new_var(&mut self) -> Type {
        let id = self.table.len() as VarId;

        // This new variable is its *own* root;
        self.table.push(VarEntry {
            parent: id,   // It is its own parent (it's a root)
            binding: None,  // It's not bound to a concrete type
            rank: 0,      // It has a rank of 0
        });

        Type::Variable(id)
    }

    // SECTION find_root / resolve

    // find_root(id): The classic Union-Find find. It takes a VarId and returns the VarId of its root, performing path compression along the way, basically shrinking the graph tree depth;
    // resolve(ty): The type-aware version. It takes any Type and "solves" it, following variables to their root and replacing them with their binding if one exists;

    /// Finds the *root* VarId for a given variable;
    /// This performs *path compression*;
    fn find_root(&mut self, var_id: VarId) -> VarId {
        let entry_parent = self.table[var_id as usize].parent;

        if entry_parent == var_id {
            // This is the root of the set;
            // Found with Self.var_id == var_id as root is it's own parent;
            var_id
        } else {
            // This is not the root, so recurse until find the set root;
            let root_id = self.find_root(entry_parent);

            // *Path Compression Optimization:*
            // On the way back up the call stack;
            // Set my parent *directly* to the root we just found.
            // This flattens the tree.
            // This way all correlated types becomes neighbors, and the three is flattened;
            self.table[var_id as usize].parent = root_id;
            
            root_id
        }
    }

    /// Fully resolves a type.
    /// Follows `Variable`s to their root and, if the root
    /// is bound, returns the bound type.
    /// 
    /// This is specially useful because of the set nature of types;
    /// Once a type can have a lot of derived object on programming languages,
    /// this is perfect to act like a type resolver in a simple, optimized and dynamic manner;
    /// 
    pub fn resolve(&mut self, ty: &Type) -> Type {
        match ty {
            // If it's a variable...
            Type::Variable(id) => {
                // ...find its set's root ID.
                let root_id = self.find_root(*id);

                // Check if that root has a binding;
                if let Some(bound_type) = &self.table[root_id as usize].clone().binding {
                    // It does! The "real" type is that binding;
                    // We must *also* resolve the binding, in case
                    // ?T was bound to `Vec<?U>`;
                    self.resolve(bound_type)
                } else {
                    // It does not. The canonical type for this
                    // set is just the root variable itself;
                    // Basically, on this point root has no defined type, so we just return a child Type, pointing to it;
                    Type::Variable(root_id)
                }
            }
            // If it's concrete, it's already solved.
            // Specially useful because this Type API is mutable, so testing it is pretty good and dynamic;
            Type::Concrete(s) => Type::Concrete(s.clone()),
            // If it's a struct, we must resolve its parameters;
            Type::Struct(name, params) => {
                // Resolve concrete types from derived types like 'Struct' one (the only one but flexible available xD);
                let resolved_params = params.iter().map(|p| self.resolve(p)).collect();
                Type::Struct(name.clone(), resolved_params)
            }
        }
    }

    // !SECTION find_root / resolve
}

impl InferenceContext {
    /// The main "algebra" solver
    /// 
    pub fn unify(&mut self, a: &Type, b: &Type) {
        let type_a = self.resolve(a);
        let type_b = self.resolve(b);

        match (type_a, type_b) {
            // Case 1: Two concrete types. Must be equal;
            // Try to bind, the type-check itself;
            (Type::Concrete(s1), Type::Concrete(s2)) => {
                if s1 != s2 {
                    panic!("Type mismatch: {} != {}", s1, s2)
                }
            }

            // Case 2: Two unbound variables. Merge their sets;
            (Type::Variable(root_a), Type::Variable(root_b)) => {
                // We just need to merge the two sets;
                self.union(root_a, root_b);
            }

            // Case 3: A variable and a concrete type. Bind the variable's set;
            (Type::Variable(root_id), concrete_type) |
            (concrete_type, Type::Variable(root_id)) => {
                self.bind(root_id, concrete_type)
            }

            // Case 4: Two structs. Must have same name + unify params;
            (Type::Struct(n1, p1), Type::Struct(n2, p2)) => {
                if n1 != n2 || p1.len() != p2.len() {
                    panic!("Struct mismatch: {} != {}", n1, n2);
                }
                // Recurse: unify all children
                for (child_a, child_b) in p1.iter().zip(p2.iter()) {
                    self.unify(child_a, child_b);
                }
            }

            // All other combinations
            (a, b) => {
                panic!("Type mismatch: {:?} != {:?}", a, b);
            }
        }
    }

    /// Helper: Binds a root variable to a type.
    /// Used to resolve an Unsigned var into a Concrete type, and bind it;
    /// 
    fn bind(&mut self, root_id: VarId, ty: Type) {
        // **CRITICAL**
        // In a real compiler, it is a must check if `ty` contains `Variable(root_id)`.
        // e.g., trying to unify ?T with Vec<?T> (an infinite type x = Vec<x>);
        // If we don't check, `resolve` will loop forever;
        // I skip this check for this "simple" implementation;

        // Bind the root of the set to the new type.
        self.table[root_id as usize].binding = Some(ty);
    }

    /// Helper: Merges two sets of variables using **union-by-rank**.
    /// 
    fn union(&mut self, root_a: VarId, root_b: VarId) {
        if root_a == root_b { return; } // Already in the same set

        let rank_a = self.table[root_a as usize].rank;
        let rank_b = self.table[root_b as usize].rank;

        // **Union by Rank Optimization:**
        // Always attach the *shorter* tree to the *taller* tree.
        // This keeps the trees from getting too deep;
        //
        if rank_a < rank_b {
            // `b` is deeper, so make `a` point to `b`;
            self.table[root_a as usize].parent = root_b;
        } else if rank_a > rank_b {
            // `a` is deeper, so make `b` point to `a`;
            self.table[root_b as usize].parent = root_a;
        } else {
            // Ranks are equal. Pick one (e.g., `b`) as the new parent
            // and *increment its rank*;
            self.table[root_a as usize].parent = root_b;
            self.table[root_b as usize].rank += 1;
        }
    }
}

fn main() {
    let mut ctx = InferenceContext::new();

    // 1. Create our variables: ?A, ?B, ?C, and ?U
    let type_a = ctx.new_var(); // ?T0 (A)
    let type_b = ctx.new_var(); // ?T1 (B)
    let type_c = ctx.new_var(); // ?T2 (C)
    let type_u = ctx.new_var(); // ?T3 (U)

    // 2. Create some concrete types
    let type_i32 = Type::Concrete("i32".to_string());
    // Vec<U?>
    let type_vec_u = Type::Struct("Vec".to_string(), vec![type_u.clone()]);
    
    println!("--- Initial State ---");
    println!("?A is {:?}", type_a); // ?T0
    println!("?B is {:?}", type_b); // ?T1
    println!("?C is {:?}", type_c); // ?T2
    println!("Vec<?U> is {:?}", type_vec_u); // Vec<?T3>
    println!("\nInternal Table:\n{:#?}", ctx.table);
    
    // 3. Unify A and B
    // This means A and B are bind to the same type;
    // !!
    println!("\n--- Unifying ?A and ?B ---");
    ctx.unify(&type_a, &type_b);
    println!("Internal Table:\n{:#?}", ctx.table);
    // ?T0's parent will be set to ?T1. ?T1's rank will become 1;

    // 4. Unify B and C
    println!("\n--- Unifying ?B and ?C ---");
    // B and C are of the same type, but here B has a higher rank,
    // so C is set as child of B;
    ctx.unify(&type_b, &type_c);
    println!("Internal Table:\n{:#?}", ctx.table);
    // ?T2's parent will be set to ?T1;

    // At this point, A and C both point to B;
    // The "HashMap" chain would be ?A -> ?B and ?C -> ?B;
    // This resolves ?A so we can see path compression;
    let rsv = ctx.resolve(&type_a);
    println!("Resolved A into: {:?}", rsv);
    
    // 5. Bind the set to a type by unifying ?A with Vec<?U>
    println!("\n--- Unifying ?A with Vec<?U> ---");
    ctx.unify(&type_a, &type_vec_u);
    println!("Internal Table:\n{:#?}", ctx.table);
    // `resolve(?A)` finds the root, which is ?T1.
    // `bind(1, Vec<?T3>)` is called.
    // ?T1 (the root) now gets its binding.

    // 6. The "Aha!" Moment: What is ?C?
    println!("\n--- What is type ?C? ---");
    let resolved_c = ctx.resolve(&type_c);
    println!("Resolved ?C is: {:?}", resolved_c); // Vec<?T3>

    // 7. Let's test the whole set. What if we bind ?U?
    println!("\n--- Unifying ?U with i32 ---");
    ctx.unify(&type_u, &type_i32);
    
    println!("\n--- What is type ?C *NOW*? ---");
    let final_c = ctx.resolve(&type_c);
    println!("Final resolved ?C is: {:?}", final_c); // Vec<i32>
}
