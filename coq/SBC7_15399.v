(* SBC7_15399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15399_00 : ~halts (TM_from_str "1RB1LC_0LC0LC_0LD1LB_1RD1RE_0RF1RG_1RA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15399_01 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LE1RD_0RC0LF_0LA0LG_0RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RD_1RE1LD_0LC0RF_0RA0RG_0LD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15399_02 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LF0RD_1LA1RE_0RC1LG_0LA0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RD_1RF0LD_1RA1LE_0LC1RG_0RA0RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15399_03 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LF1RD_0RE1LB_0RC0LF_0LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RD_1RF1LD_0LE1RB_0LC0RF_0RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15399_04 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LF1RD_0RE1LB_1LD0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RD_1RF1LD_0LE1RB_1RD0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_05 : ~halts (TM_from_str "1RB1LC_0LC0LE_---0RD_1LE0RA_0LF0RG_1RA1RD_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_06 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC1LF_0LA1RG_0RC0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC1RF_0RA1LG_0LC0LD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15399_07 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LF0RD_1LE1RB_1RE0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RF0LD_1RE1LB_1LE0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15399_08 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_0RE0RB_1LG1RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15399_09 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_0RE0RB_1LG1RF_0RD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_10 : ~halts (TM_from_str "1RB1LC_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_11 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC0LF_0LA0RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC0RF_0RA0LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_12 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RB_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LB_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15399_13 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LB_0LA1RG_0RD---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RB_0RA1LG_0LD---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15399_14 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LF_0LA0LD_---0RG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RF_0RA0RD_---0LG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
