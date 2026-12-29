(* BSIM7_11524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61102357533431 ops=25026000 p=12 *)
Lemma bsim_11524_00 : halts (TM_from_str "1RB0RA_1LC1RA_0RG1LD_1LE1LG_1RF---_0LB1LF_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25026016). vm_cast_no_check (eq_refl (Some true)). Qed.
