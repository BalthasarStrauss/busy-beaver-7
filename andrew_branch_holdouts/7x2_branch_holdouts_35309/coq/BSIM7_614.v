(* BSIM7_614.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130632619703 ops=1496085 p=12 *)
Lemma bsim_614_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1496101). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492423 ops=1502257 p=12 *)
Lemma bsim_614_01 : halts (TM_from_str "1RB0LE_1LC1RG_1RG0LD_1RE0LA_0LF---_0RC1LB_1LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1502273). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597859 ops=1502257 p=12 *)
Lemma bsim_614_02 : halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LB0LA_1LF0RE_0LG---_0RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1502273). vm_cast_no_check (eq_refl (Some true)). Qed.
