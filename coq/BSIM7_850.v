(* BSIM7_850.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=714725778261035 ops=46770384 p=10 *)
Lemma bsim_850_00 : halts (TM_from_str "1RB---_0RC1RF_1LD1RC_0LE1RE_0LG1RA_1LG0RB_1RD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46770400). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=234245287608443 ops=46815197 p=12 *)
Lemma bsim_850_01 : halts (TM_from_str "1RB1RD_1LC1RG_0RE0LD_0LB0LD_0RF1RE_0RA1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46815213). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=224905838249522 ops=46821721 p=8 *)
Lemma bsim_850_02 : halts (TM_from_str "1RB1RC_0RC1LF_1LD0RE_0LE1RG_1RA0RF_0LB0LD_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
