(* SBC7_17773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17773_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_0RB0LF_0RE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_0LB0RF_0LE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17773_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1LD_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1RD_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17773_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1RC_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1LC_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17773_03 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17773_04 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RA_1RE1LE_1LF0LA_1LG1LF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LA_1LE1RE_1RF0RA_1RG1RF_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F G [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17773_05 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF0RB_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF0LB_1LG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17773_06 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF1LB_1RG---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF1RB_1LG---_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17773_07 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF1LF_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF1RF_1LG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_17773_08 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LD_0RG1RF_---0RG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RD_0LG1LF_---0LG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_17773_09 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB1LD_0RG1RF_---0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB1RD_0LG1LF_---0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17773_10 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD1LF_1LE1RG_1LC---_0LA0LB_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0LD1RF_1RE1LG_1RC---_0RA0RB_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17773_11 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0RD_0RB0RG_0LC1LF_0LD0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0LD_0LB0LG_0RC1RF_0RD0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17773_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_0LG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_0RG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17773_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17773_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1RD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1LD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
