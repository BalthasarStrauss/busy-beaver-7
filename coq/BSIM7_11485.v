(* BSIM7_11485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572120948379 ops=47496740 p=12 *)
Lemma bsim_11485_00 : halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_0LE1RG_1LC---_1LC0RA_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496756). vm_cast_no_check (eq_refl (Some true)). Qed.
