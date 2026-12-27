(* BSIM7_7989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23455916509042 ops=21089334 p=12 *)
Lemma bsim_7989_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD1LG_0RD0LE_1LA0LF_0LC---_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21089350). vm_cast_no_check (eq_refl (Some true)). Qed.
