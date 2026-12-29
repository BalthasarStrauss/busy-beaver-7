(* BSIM7_368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222473441376 ops=2295675 p=8 *)
Lemma bsim_368_00 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2295691). vm_cast_no_check (eq_refl (Some true)). Qed.
