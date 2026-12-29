(* SBC7_217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_217_00 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LB1RB_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_217_01 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LB1RD_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_217_02 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LB1RD_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_217_03 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_217_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LG_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RG_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_217_05 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LG_1LG1LC_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RG_1RG1RC_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_217_06 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LG_1LG1RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RG_1RG1LE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_217_07 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_0LE0RB_1LA1LB_0RG0LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_0RE0LB_1RA1RB_0LG0RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_217_08 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_0LE1LF_1LA1LB_0RG0LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_0RE1RF_1RA1RB_0LG0RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_217_09 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_0LE1RF_1LA1LB_0RG0LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_0RE1LF_1RA1RB_0LG0RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_217_10 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1RD_1LE0RE_1RG0LB_0RE0RD_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_217_11 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1RD_1RE1RD_1LF1RG_1LD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_217_12 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1RD_1RE1RD_1LF1RG_1RD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_217_13 : ~halts (TM_from_str "1RB---_0LC1LG_0LD1LB_1LE0LA_0RF1RB_1LC0RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_217_14 : ~halts (TM_from_str "1RB---_0LC1LG_0LD1LB_1LE0LA_0RF1RB_1LC0RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
