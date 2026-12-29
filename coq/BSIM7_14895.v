(* BSIM7_14895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43951381460110 ops=26094875 p=12 *)
Lemma bsim_14895_00 : halts (TM_from_str "1RB---_1RC0RF_0RD1RA_1RE0LA_1LF1RB_0RE0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26094891). vm_cast_no_check (eq_refl (Some true)). Qed.
