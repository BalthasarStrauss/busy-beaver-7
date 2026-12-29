(* SBC7_050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 50) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_050_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LG1LA_0LF0RE_0RG0LD_1RE1LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RG1RA_0RF0LE_0LG0RD_1LE1RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_050_01 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1LD_0LB1LE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_050_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1LD_0LB1LE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_050_03 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1RD_0LB0RE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_050_04 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1RA1LF_0RF0RB_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1LA1RF_0LF0LB_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_050_05 : ~halts (TM_from_str "1RB---_0LC1LF_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_050_06 : ~halts (TM_from_str "1RB---_0LC1LF_0RE0LD_1LB1LE_1LC1LA_1LD1RG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0LE0RD_1RB1RE_1RC1RA_1RD1LG_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_050_07 : ~halts (TM_from_str "1RB---_0LC1LF_0RE1RD_1RE1RB_1LF1RG_1RC0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_050_08 : ~halts (TM_from_str "1RB---_0LC1LF_1LD1LC_0LE0LB_1LA1RF_1RG0RE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RD1RC_0RE0RB_1RA1LF_1LG0LE_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_050_09 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LG_1LB1RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RG_1RB1LE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_050_10 : ~halts (TM_from_str "1RB---_0LC1LF_1RG0LD_1LE1LG_1LA0LB_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LG0RD_1RE1RG_1RA0RB_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_050_11 : ~halts (TM_from_str "1RB---_0LC1LG_0LD1LB_1LE0LA_0RF1RB_1LC1LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RD1RB_1RE0RA_0LF1LB_1RC1RA_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_050_12 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_050_13 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_050_14 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
