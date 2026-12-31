(* SBC7_19882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE0LG_0LB0LD_1RB0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE0RG_0RB0RD_1LB0LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE0LG_0LB0LD_1RB1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE0RG_0RB0RD_1LB1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE0LG_0LB0LD_1RF0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE0RG_0RB0RD_1LF0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RB0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LB0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LB0LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RB1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LB1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LB1LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19882_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RF0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LF0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19882_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0LG_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0RG_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19882_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0LG_0RF1LF_1RC---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0RG_0LF1RF_1LC---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19882_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0RA_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0LA_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19882_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RG1LD_0LE0RE_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LG1RD_0RE0LE_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19882_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1RD_1LA1LE_0RA1LE_0LG---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1LD_1RA1RE_0LA1RE_0RG---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19882_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1RD_1LA1RC_0RA1LE_0LG---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1LD_1RA1LC_0LA1RE_0RG---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19882_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RA1LD_1LE0LG_1RA0RD_0LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LA1RD_1RE0RG_1LA0LD_0RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
