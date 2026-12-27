(* BSIM7_2903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72636156997022 ops=36517480 p=8 *)
Lemma bsim_2903_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1RG1LB_0RC1RF_1LE0RC_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36517496). vm_cast_no_check (eq_refl (Some true)). Qed.
