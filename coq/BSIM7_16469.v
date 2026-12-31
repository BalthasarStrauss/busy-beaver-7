(* BSIM7_16469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50263048283 ops=21141770 p=12 *)
Lemma bsim_16469_00 : halts (TM_from_str "1RB0RD_1RC0LF_1LD1LA_1RG0LE_1RA1RC_0RE1LB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21141786). vm_cast_no_check (eq_refl (Some true)). Qed.
