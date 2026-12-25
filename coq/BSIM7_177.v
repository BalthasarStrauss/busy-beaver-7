(* BSIM7_177.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46282119219412 ops=21017175 p=12 *)
Lemma bsim_177_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LD1LB_0LE1LD_1RA1LF_1LG1LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21017191). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=159649319042336 ops=23403487 p=8 *)
Lemma bsim_177_01 : halts (TM_from_str "1RB1RF_0RC1RB_1LD1RG_0LE0RF_1LF0RC_1RA0LD_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23403503). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90202674792 ops=26147775 p=12 *)
Lemma bsim_177_02 : halts (TM_from_str "1RB0RF_0LC1RA_1LD1LC_1RD0RE_0RG1LF_1LA0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147791). vm_cast_no_check (eq_refl (Some true)). Qed.
