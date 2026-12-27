(* BSIM7_11113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557980073194 ops=34342108 p=7 *)
Lemma bsim_11113_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RG_1RC0RE_1RB---_0RC1RE_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
