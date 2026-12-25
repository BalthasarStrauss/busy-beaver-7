(* BSIM7_788.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8839599109253 ops=20046168 p=12 *)
Lemma bsim_788_00 : halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_0LE1LD_1RF0LG_0RA0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20046184). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3313738953856 ops=20169562 p=12 *)
Lemma bsim_788_01 : halts (TM_from_str "1RB1LB_0LC1RF_---1RD_1LE1LF_1LA0LD_1LA0RG_1RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20169578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5217333790370 ops=20462777 p=12 *)
Lemma bsim_788_02 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RB1RE_1LD0RF_1RG0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
