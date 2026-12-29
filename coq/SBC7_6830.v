(* SBC7_6830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6830_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
