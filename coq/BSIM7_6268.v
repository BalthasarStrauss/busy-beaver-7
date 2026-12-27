(* BSIM7_6268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43959282233678 ops=21523335 p=12 *)
Lemma bsim_6268_00 : halts (TM_from_str "1RB1LC_1RC0LA_1RD0LF_1RE0RD_1LB0RG_0LB1RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21523351). vm_cast_no_check (eq_refl (Some true)). Qed.
