(* BSIM7_5906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176921189273455 ops=37046485 p=12 *)
Lemma bsim_5906_00 : halts (TM_from_str "1RB0LF_1RC1RE_1LD1RA_---1RB_1LF1RF_0RD1LG_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.
