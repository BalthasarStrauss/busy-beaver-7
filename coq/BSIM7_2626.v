(* BSIM7_2626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181256455332026 ops=31857713 p=10 *)
Lemma bsim_2626_00 : halts (TM_from_str "1RB0LA_0RC0LE_1LD1RF_1LE---_0LA1RC_1RG0RB_1LC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31857729). vm_cast_no_check (eq_refl (Some true)). Qed.
