(* BSIM7_13277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39824252985 ops=41137697 p=8 *)
Lemma bsim_13277_00 : halts (TM_from_str "1RB0LG_1RC1RF_0LD0RE_1LA1LE_0RA0LD_1LE---_1RA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41137713). vm_cast_no_check (eq_refl (Some true)). Qed.
