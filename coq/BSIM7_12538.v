(* BSIM7_12538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464930 ops=34342108 p=7 *)
Lemma bsim_12538_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1RC0RE_1RB0LE_0RC1RG_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
