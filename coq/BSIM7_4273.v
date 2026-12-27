(* BSIM7_4273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65578835188 ops=21592599 p=12 *)
Lemma bsim_4273_00 : halts (TM_from_str "1RB1RC_1LC1LF_1RA1RD_1RB1LE_1LG0LB_1LD0RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21592615). vm_cast_no_check (eq_refl (Some true)). Qed.
