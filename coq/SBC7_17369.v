(* SBC7_17369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17369_00 : ~halts (TM_from_str "1RB0RC_0LA1LC_1LD1RF_1LE0LG_0LF0LB_1RA1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1RD1LF_1RE0RG_0RF0RB_1LA1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17369_01 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17369_02 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB0LC_0LG1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB0RC_0RG1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17369_03 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LE1RD_1LE0RA_1LB1LC_0LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RE1LD_1RE0LA_1RB1RC_0RG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17369_04 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LD_1RA0LE_0LF0LB_1LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RD_1LA0RE_0RF0RB_1RD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17369_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_1LC1LF_1RF0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_1RC1RF_1LF0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17369_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17369_07 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LF_0LF0RA_0RD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RF_0RF0LA_0LD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17369_08 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RG_1LE0LF_1RD1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LG_1RE0RF_1LD1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17369_09 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_0LE---_1LG0LF_1LG1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_1RD1LA_0RE---_1RG0RF_1RG1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17369_10 : ~halts (TM_from_str "1RB0RD_0RC1LA_1RD0LD_0LE1RB_1LA1LF_1LG---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RA_1LD0RD_0RE1LB_1RA1RF_1RG---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17369_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_0LF1LG_1RF0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_0RF1RG_1LF0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17369_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_0RE1LF_0LG1LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_0LE1RF_0RG1RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17369_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RE1LD_0LE1LC_1LF0LE_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LE1RD_0RE1RC_1RF0RE_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17369_14 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LC1LA_0RE1RD_1LF0LB_1LG---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RC1RA_0LE1LD_1RF0RB_1RG---_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
