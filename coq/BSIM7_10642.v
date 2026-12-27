(* BSIM7_10642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24455092856 ops=32790779 p=3 *)
Lemma bsim_10642_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RB1LC_0LC0RE_1RD0RG_---1RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 32790795). vm_cast_no_check (eq_refl (Some true)). Qed.
