(* BSIM7_2818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44248519828389 ops=35296937 p=12 *)
Lemma bsim_2818_00 : halts (TM_from_str "1RB0LE_0RC1LG_0RD---_0RE1RD_0RF1LA_1LA1RB_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35296953). vm_cast_no_check (eq_refl (Some true)). Qed.
