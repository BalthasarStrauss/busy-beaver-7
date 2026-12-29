(* BSIM7_12057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84442761449285 ops=36130850 p=12 *)
Lemma bsim_12057_00 : halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_1LD1LE_1LB0RE_---1LG_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36130866). vm_cast_no_check (eq_refl (Some true)). Qed.
