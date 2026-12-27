(* BSIM7_1976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80064134037724 ops=28556905 p=12 *)
Lemma bsim_1976_00 : halts (TM_from_str "1RB1RF_0RC0RB_1LD1LF_0LE---_1LA1RB_1LG0LC_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28556921). vm_cast_no_check (eq_refl (Some true)). Qed.
