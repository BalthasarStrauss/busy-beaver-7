(* BSIM7_892.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11949260782997 ops=34007865 p=10 *)
Lemma bsim_892_00 : halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LD_1RF1LE_1RC0RG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34007881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87639828119377 ops=34113024 p=7 *)
Lemma bsim_892_01 : halts (TM_from_str "1RB0RC_0LA1RG_1RD1LB_1LC0RE_0RB1RF_0LB---_1RD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61086282896029 ops=34186805 p=12 *)
Lemma bsim_892_02 : halts (TM_from_str "1RB0LC_1RC1RB_0LD0RB_1LG1RE_1LF0LC_0LA1LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34186821). vm_cast_no_check (eq_refl (Some true)). Qed.
