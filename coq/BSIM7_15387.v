(* BSIM7_15387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6015203218326 ops=21295267 p=4 *)
Lemma bsim_15387_00 : halts (TM_from_str "1RB1LG_1LC1RE_0LD1LB_1LA1LB_0RF0RA_0LG1RB_0LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21295283). vm_cast_no_check (eq_refl (Some true)). Qed.
