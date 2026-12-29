(* BSIM7_11577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144297966544850 ops=32125895 p=12 *)
Lemma bsim_11577_00 : halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_1LA0LG_1RB0RF_0RB---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32125911). vm_cast_no_check (eq_refl (Some true)). Qed.
