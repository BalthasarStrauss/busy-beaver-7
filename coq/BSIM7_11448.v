(* BSIM7_11448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276968180645 ops=47431620 p=12 *)
Lemma bsim_11448_00 : halts (TM_from_str "1RB1LD_1LC1LG_1LE1RA_0LE0LB_1RF0LB_---1RG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47431636). vm_cast_no_check (eq_refl (Some true)). Qed.
