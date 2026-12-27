(* BSIM7_3123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17546856170978 ops=37591706 p=12 *)
Lemma bsim_3123_00 : halts (TM_from_str "1RB1LB_0RC0LB_0LD0RF_1LE1RF_0LA1RE_1RG---_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37591722). vm_cast_no_check (eq_refl (Some true)). Qed.
