(* BSIM7_14257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26388432325018 ops=23915096 p=12 *)
Lemma bsim_14257_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1RD0LE_---1LF_0LA1LF_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23915112). vm_cast_no_check (eq_refl (Some true)). Qed.
