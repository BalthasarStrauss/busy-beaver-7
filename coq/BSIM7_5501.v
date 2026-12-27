(* BSIM7_5501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481498319059 ops=35243885 p=12 *)
Lemma bsim_5501_00 : halts (TM_from_str "1RB0LC_0LA1RF_0LD---_1RE1LA_1LF0RE_0RG0LG_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243901). vm_cast_no_check (eq_refl (Some true)). Qed.
