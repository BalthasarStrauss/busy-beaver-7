(* BSIM7_3841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57092385800058 ops=33314006 p=12 *)
Lemma bsim_3841_00 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33314022). vm_cast_no_check (eq_refl (Some true)). Qed.
