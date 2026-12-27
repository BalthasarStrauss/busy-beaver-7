(* BSIM7_6310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=365770839412 ops=28764672 p=8 *)
Lemma bsim_6310_00 : halts (TM_from_str "1RB1LE_1LC1RG_1LD1RC_---1LA_1LF0LA_1RG1LC_1LF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28764688). vm_cast_no_check (eq_refl (Some true)). Qed.
