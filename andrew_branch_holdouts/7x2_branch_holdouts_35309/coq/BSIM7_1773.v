(* BSIM7_1773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2959483095018 ops=5360190 p=9 *)
Lemma bsim_1773_00 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RE_1RB1LA_---1RF_1RG0LC_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 5360206). vm_cast_no_check (eq_refl (Some true)). Qed.
