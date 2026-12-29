(* BSIM7_5917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824192 ops=88784010 p=9 *)
Lemma bsim_5917_00 : halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RG_0RA0LF_1RD1LF_1LG1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
