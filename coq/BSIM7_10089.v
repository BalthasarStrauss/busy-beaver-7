(* BSIM7_10089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907571860764 ops=23539285 p=4 *)
Lemma bsim_10089_00 : halts (TM_from_str "1RB1LG_1LC1RC_1LD0RB_1LA0LE_1LF---_1LC0RG_1RF1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539301). vm_cast_no_check (eq_refl (Some true)). Qed.
