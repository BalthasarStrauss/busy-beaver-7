(* BSIM7_4097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127818900059292 ops=31458393 p=9 *)
Lemma bsim_4097_00 : halts (TM_from_str "1RB1RC_0LC1LE_0RA1RD_1LB0RF_1LF0LB_0RG1LA_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31458409). vm_cast_no_check (eq_refl (Some true)). Qed.
