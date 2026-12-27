(* BSIM7_9568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11028331226981 ops=20114790 p=12 *)
Lemma bsim_9568_00 : halts (TM_from_str "1RB0RB_0RC0LC_1RD0RG_1LE1RA_1LF0LE_1RD0LE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20114806). vm_cast_no_check (eq_refl (Some true)). Qed.
