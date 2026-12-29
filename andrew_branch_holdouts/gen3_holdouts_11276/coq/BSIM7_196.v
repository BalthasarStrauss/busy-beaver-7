(* BSIM7_196.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51526859612 ops=807208 p=12 *)
Lemma bsim_196_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=51526859606 ops=807208 p=12 *)
Lemma bsim_196_01 : ~ halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=51526859613 ops=807208 p=12 *)
Lemma bsim_196_02 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.
