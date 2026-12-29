(* SBC7_473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_473_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RF_1RE1RA_1LF0LB_1RC0LG_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_473_01 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0LB_1LE0RG_1RD1RF_0RD1LC_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_473_02 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_473_03 : ~halts (TM_from_str "1RB---_0RC1LB_0RD0RG_1LE1LA_1LF0LC_1RC0LD_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0LD0LG_1RE1RA_1RF0RC_1LC0RD_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_473_04 : ~halts (TM_from_str "1RB---_0RC1LB_0RD1LE_1LD1LA_1RF0LC_1LE1RG_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_473_05 : ~halts (TM_from_str "1RB---_0RC1LB_0RD1RF_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0LD1LF_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_473_06 : ~halts (TM_from_str "1RB---_0RC1LB_0RD1RF_1LE1RB_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0LD1LF_1RE1LB_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_473_07 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1LB_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LD_0RE1RB_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_473_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1LG_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LD_0RE1RG_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_473_09 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1RB_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LD_0RE1LB_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_473_10 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1RB_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LD_0RE1LB_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_473_11 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RE_1LE1LF_1LA1RC_1RG0LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LE_1RE1RF_1RA1LC_1LG0RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_473_12 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RE_1LE1LF_1LA1RC_1RG0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LE_1RE1RF_1RA1LC_1LG0RD_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_473_13 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE1LF_0LA1LC_0LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE1RF_0RA1RC_0RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_473_14 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE1LF_0LF1LC_0LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE1RF_0RF1RC_0RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
