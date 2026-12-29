(* BSIM7_203.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51526859661 ops=807208 p=12 *)
Lemma bsim_203_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51526859614 ops=807208 p=12 *)
Lemma bsim_203_01 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51526859616 ops=807208 p=12 *)
Lemma bsim_203_02 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.
