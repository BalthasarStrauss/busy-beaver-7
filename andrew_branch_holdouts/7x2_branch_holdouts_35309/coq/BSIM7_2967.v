(* BSIM7_2967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36117148663 ops=26151919 p=12 *)
Lemma bsim_2967_00 : halts (TM_from_str "1RB0LG_0RC1RB_0LD1RG_0LE---_1RC1RF_1LA1LG_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
