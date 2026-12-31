(* BSIM7_18710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42218701640577 ops=24352458 p=12 *)
Lemma bsim_18710_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LE1LC_1LF1LG_0RB---_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24352474). vm_cast_no_check (eq_refl (Some true)). Qed.
