(* BSIM7_11649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76720554270635 ops=46338971 p=10 *)
Lemma bsim_11649_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB1RD_0LB1LF_0LG0RG_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46338987). vm_cast_no_check (eq_refl (Some true)). Qed.
