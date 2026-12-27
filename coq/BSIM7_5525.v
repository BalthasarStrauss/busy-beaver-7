(* BSIM7_5525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790654006589 ops=20760785 p=12 *)
Lemma bsim_5525_00 : halts (TM_from_str "1RB0LG_1RC---_1RD1RC_0RE1RF_0LF1RE_1LA0RB_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
