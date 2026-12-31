(* SBC7_15392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15392_00 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1RF0RE_1RD1RD_1LB0LE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1LF0LE_1LD1LD_1RB0RE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15392_01 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LB_0RF0RE_0RD1RE_1LF1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RB_0LF0LE_0LD1LE_1RF1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15392_02 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LB_1LD1LE_1LF1RE_1LC0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RB_1RD1RE_1RF1LE_1RC0LG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15392_03 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LB_1LF0RE_0RC1LC_1LC1LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RB_1RF0LE_0LC1RC_1RC1RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15392_04 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LB_1LF0RE_0RC1LC_1LC1LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RB_1RF0LE_0LC1RC_1RC1RD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15392_05 : ~halts (TM_from_str "1RB1LC_0LA1RB_0RD0RB_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_0LD0LB_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15392_06 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RE_0RE0LE_1LF0RF_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15392_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD---_1LE0RA_1RD1LF_1LG1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD---_1RE0LA_1LD1RF_1RG1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15392_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD---_1LE0RA_1RD1LF_1LG1LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD---_1RE0LA_1LD1RF_1RG1RF_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15392_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD---_1LE0RA_1RD1RF_1LG1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD---_1RE0LA_1LD1LF_1RG1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15392_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD---_1LE0RA_1RD1RF_1LG1LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD---_1RE0LA_1LD1LF_1RG1RF_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15392_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD---_1LE0RA_1RF1LG_1LC0RA_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD---_1RE0LA_1LF1RG_1RC0LA_1RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_15392_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0RB_0RE0LD_1RF0LB_1LE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15392_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0RB_1RE0LB_1LF0RB_1LG0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0LB_1LE0RB_1RF0LB_1RG0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15392_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB0RB_0RE0RG_0LF1RA_1LA1LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
