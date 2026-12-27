(* BSIM7_5720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18110537450099 ops=20482885 p=12 *)
Lemma bsim_5720_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LG_0LB0LF_1RB0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20482901). vm_cast_no_check (eq_refl (Some true)). Qed.
