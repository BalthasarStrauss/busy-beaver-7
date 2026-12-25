(* BSIM7_989.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1170449098863 ops=34303922 p=6 *)
Lemma bsim_989_00 : halts (TM_from_str "1RB0LD_1LC0RG_1RE1LD_1RA0LB_1RG0RF_0LD---_0RA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34303938). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43126962470914 ops=34376361 p=7 *)
Lemma bsim_989_01 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_1RG1LF_0LG0RF_0RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34376377). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57569237026936 ops=34399103 p=12 *)
Lemma bsim_989_02 : halts (TM_from_str "1RB1RG_1RC0RE_1LC1LD_0LE0RE_0RA0LF_1LD---_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34399119). vm_cast_no_check (eq_refl (Some true)). Qed.
