(* BSIM7_5174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130132846385501 ops=31431120 p=10 *)
Lemma bsim_5174_00 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_1LE0RA_1LF1RA_0RD0LG_1RD0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.
