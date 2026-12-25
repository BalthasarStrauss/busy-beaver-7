(* BSIM7_988.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618545010742 ops=34033281 p=8 *)
Lemma bsim_988_00 : halts (TM_from_str "1RB0RA_1RC0RG_0LD1RA_1LG0LE_1LD1LF_1LA---_0RC1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34033297). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107557984235779 ops=34103007 p=7 *)
Lemma bsim_988_01 : halts (TM_from_str "1RB1RE_1LC---_1RA0LD_0LE1LB_0RF1LG_1LE0LB_0RD0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50304529023045 ops=34134383 p=12 *)
Lemma bsim_988_02 : halts (TM_from_str "1RB1LD_1RC0RA_1LD1RE_0LA1LD_1RF0LB_---1RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34134399). vm_cast_no_check (eq_refl (Some true)). Qed.
