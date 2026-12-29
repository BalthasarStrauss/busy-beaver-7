(* BSIM7_957.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175106018984 ops=1715763 p=8 *)
Lemma bsim_957_00 : halts (TM_from_str "1RB---_1LC1RA_0LD0RC_1RE0LF_0RB0RF_0RG1LD_0LB0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1715779). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135294618373 ops=1719301 p=12 *)
Lemma bsim_957_01 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA0RF_0LF0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1719317). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135294618497 ops=1719301 p=12 *)
Lemma bsim_957_02 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA0RF_1LF0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1719317). vm_cast_no_check (eq_refl (Some true)). Qed.
