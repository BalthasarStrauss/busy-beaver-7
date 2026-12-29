(* BSIM7_14695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59586596584545 ops=24316483 p=12 *)
Lemma bsim_14695_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB1RF_1LG0RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316499). vm_cast_no_check (eq_refl (Some true)). Qed.
