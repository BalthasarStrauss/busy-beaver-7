(* BSIM7_14020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34080037032049 ops=23447447 p=12 *)
Lemma bsim_14020_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_1LA0LG_1LF---_0LD1LF_1LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.
