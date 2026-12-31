(* BSIM7_16284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148035024000677 ops=21105032 p=12 *)
Lemma bsim_16284_00 : halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RC_1RA0LE_0RG0RE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21105048). vm_cast_no_check (eq_refl (Some true)). Qed.
