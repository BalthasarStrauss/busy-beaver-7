(* BSIM7_3678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17223729698751 ops=23962077 p=12 *)
Lemma bsim_3678_00 : halts (TM_from_str "1RB0LA_1RC0LE_1LD1RF_1LA0RB_0RC1RA_---0RG_0RE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23962093). vm_cast_no_check (eq_refl (Some true)). Qed.
