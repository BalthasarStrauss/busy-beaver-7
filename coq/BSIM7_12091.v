(* BSIM7_12091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65949333992 ops=21925254 p=12 *)
Lemma bsim_12091_00 : halts (TM_from_str "1RB1LC_1RC1RF_0LD1LG_---1LE_1LA0LB_0RB0RE_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21925270). vm_cast_no_check (eq_refl (Some true)). Qed.
