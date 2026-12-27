(* BSIM7_7338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7199073689511 ops=20712668 p=12 *)
Lemma bsim_7338_00 : halts (TM_from_str "1RB0LE_1RC0RB_0RD0LG_1LE---_1LF1LF_1LA0LG_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20712684). vm_cast_no_check (eq_refl (Some true)). Qed.
