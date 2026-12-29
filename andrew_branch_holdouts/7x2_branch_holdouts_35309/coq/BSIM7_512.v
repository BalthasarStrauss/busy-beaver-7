(* BSIM7_512.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12628237777 ops=954142 p=9 *)
Lemma bsim_512_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_0RG0RE_0LA1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11885276111 ops=954142 p=9 *)
Lemma bsim_512_01 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11142395695 ops=954142 p=9 *)
Lemma bsim_512_02 : halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_1LC0LD_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954158). vm_cast_no_check (eq_refl (Some true)). Qed.
