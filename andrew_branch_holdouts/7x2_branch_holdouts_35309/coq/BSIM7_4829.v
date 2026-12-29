(* BSIM7_4829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84008988808 ops=43268868 p=10 *)
Lemma bsim_4829_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RF0LD_0LE1RG_0LB1LF_1LD0RB_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43268884). vm_cast_no_check (eq_refl (Some true)). Qed.
