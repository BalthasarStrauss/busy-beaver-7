(* BSIM7_119.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61212519393659 ops=39670212 p=12 *)
Lemma bsim_119_00 : halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC0LD_---1RF_0RA1RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39670228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82096809487832 ops=46135918 p=12 *)
Lemma bsim_119_01 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_0RE1LG_1LF1RF_1LA0LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46135934). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512671082884 ops=48110405 p=12 *)
Lemma bsim_119_02 : halts (TM_from_str "1RB1RG_0RC1LC_0LD0RA_1LE0RA_1RD0LF_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
