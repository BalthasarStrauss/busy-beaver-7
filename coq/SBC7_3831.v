(* SBC7_3831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3831_00 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_1RE---_1RF0RD_1LB1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RD0LD_1LE---_1LF0LD_1RB1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3831_01 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_1RE---_1RF1RB_1LB1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RD0LD_1LE---_1LF1LB_1RB1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3831_02 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RC0RD_1RE0LG_1LA1RB_1LD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LC0LD_1LE0RG_1RA1LB_1RD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3831_03 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3831_04 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RF1LD_1LE0RE_0LC0RB_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LF1RD_1RE0LE_0RC0LB_0LD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3831_05 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RG1LD_1LE0RB_0RF0RA_0LB1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LG1RD_1RE0LB_0LF0LA_0RB1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3831_06 : ~halts (TM_from_str "1RB0LF_0LC1RA_0LD1LC_1RD1RE_0RA0RG_0LB---_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3831_07 : ~halts (TM_from_str "1RB0LF_0LC1RA_0RF0RD_1RE---_0RF0RB_1LG0RA_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3831_08 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LA0RD_1RE0LG_0RF0RB_1RG0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3831_09 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LF0RD_1RE0LC_0RB0RC_1LD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LA_1RF0LD_1LE0RC_0LB0LC_1RD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3831_10 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RB1RD_1RE---_1LA0RG_1LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3831_11 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RB1RD_1RE---_1LA0RG_1LA1LE_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3831_12 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RB1RD_1RE---_1LA0RG_1LC1LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3831_13 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RB1RD_1RE---_1LA0RG_1LC1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3831_14 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
