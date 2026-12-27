(* BSIM7_6704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240714364 ops=26169053 p=12 *)
Lemma bsim_6704_00 : halts (TM_from_str "1RB1LF_0RC---_1LD1RD_1RE0LE_1LA1RE_1LC0RG_0LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169069). vm_cast_no_check (eq_refl (Some true)). Qed.
