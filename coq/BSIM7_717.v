(* BSIM7_717.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=135496769573 ops=36985925 p=12 *)
Lemma bsim_717_00 : ~ halts (TM_from_str "1RB0RA_1LC0LG_1LD0LB_0LE0RC_1RF0LF_1RA---_1LD0RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36985941). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=144753749150715 ops=37046485 p=12 *)
Lemma bsim_717_01 : halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE1RE_0RG1LF_0RB0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=118604904131754 ops=37101156 p=12 *)
Lemma bsim_717_02 : halts (TM_from_str "1RB1LB_0RC0RG_1RD0RC_0LE0LG_0LA1LF_0LD---_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37101172). vm_cast_no_check (eq_refl (Some true)). Qed.
