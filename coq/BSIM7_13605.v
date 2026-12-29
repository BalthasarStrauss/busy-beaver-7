(* BSIM7_13605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37886598818 ops=22012107 p=12 *)
Lemma bsim_13605_00 : halts (TM_from_str "1RB0RF_1LC1LF_1LF1LD_1RE0LC_1RG1RD_1RA1LB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012123). vm_cast_no_check (eq_refl (Some true)). Qed.
