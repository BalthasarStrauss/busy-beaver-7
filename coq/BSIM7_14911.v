(* BSIM7_14911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54143422693 ops=26151919 p=12 *)
Lemma bsim_14911_00 : halts (TM_from_str "1RB0LD_1LC1RB_0LG1RD_1LG1LE_---1RF_1LG0RC_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
