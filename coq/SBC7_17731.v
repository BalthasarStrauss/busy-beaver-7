(* SBC7_17731.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17731) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17731_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_---1RD_1LD1LA_1LF1LG_0RD1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_---1LD_1RD1RA_1RF1RG_0LD1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17731_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17731_02 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RG1LD_0LE0LF_0RF0LB_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_0LG1RD_0RE0RF_0LF0RB_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17731_03 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RG1LD_0RB0LF_0RF0LC_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_0LG1RD_0LB0RF_0LF0RC_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17731_04 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_1RG0LA_1LB1LC_0RE0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_1LG0RA_1RB1RC_0LE0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17731_05 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LA1RD_0LE1LD_1RF0LB_0RG---_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_0RA1LD_0RE1RD_1LF0RB_0LG---_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17731_06 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RG0RD_0LA1LE_0LF0RB_1RA1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0LG0LD_0RA1RE_0RF0LB_1LA1RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17731_07 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LA1RD_0LG0RB_1RF1LD_0RC---_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0RA1LD_0RG0LB_1LF1RD_0LC---_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17731_08 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RF1LD_0RA0LC_1LB0RG_0LA1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1LF1RD_0LA0RC_1RB0LG_0RA1LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17731_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RB0LD_1LE0LA_1LC0RF_0RA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LB0RD_1RE0RA_1RC0LF_0LA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17731_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17731_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF1LD_0RE0LA_0LF1LC_1RA0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RF1RD_0LE0RA_0RF1RC_1LA0RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17731_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17731_13 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RG_1LE0RE_0LA1LF_1LB0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LG_1RE0LE_0RA1RF_1RB0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=1 *)
Lemma sbc7_17731_14 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RA_1RE1RG_1LA0LF_1RE1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD1LA_1LE1LG_1RA0RF_1LE1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [0] [0] [1] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [1;0;1;1;1;0] [1] [1;1;0;0;1;0] 15000%N. Qed.
