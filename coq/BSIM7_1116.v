(* BSIM7_1116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150024892702176 ops=20753998 p=12 *)
Lemma bsim_1116_00 : halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_0LF1LG_1RB1LF_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20754014). vm_cast_no_check (eq_refl (Some true)). Qed.
