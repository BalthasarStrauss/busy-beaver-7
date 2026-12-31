(* SBC7_15264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15264_00 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RA1LD_1LE0LG_0LB0LD_0RC1RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0LA1RD_1RE0RG_0RB0RD_0LC1LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15264_01 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RA1LD_1LE1LG_0LB0LD_0RC1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0LA1RD_1RE1RG_0RB0RD_0LC1LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_02 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15264_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RC1RD_1LB0RE_0RB1RG_1RE1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15264_04 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_05 : ~halts (TM_from_str "1RB1LA_1LC0LG_0RC0LD_1RE1LF_0RF---_0LA0RB_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_0LC0RD_1LE1RF_0LF---_0RA0LB_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15264_06 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LA1RD_0RF0RE_1LF0RC_1RC0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15264_07 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_1LE---_1LF1LF_0LB0RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_1RE---_1RF1RF_0RB0LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15264_08 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_1LE---_1RF1LF_0LB0RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_1RE---_1LF1RF_0RB0LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA1RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA1LB_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_1LF0LG_1RG1LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_1RF0RG_1LG1RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_1LF0LG_1RG1LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_1RF0RG_1LG1RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15264_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RF_1LF0LG_1RB1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LF_1RF0RG_1LB1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15264_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RF_1LF0LG_1RG0LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LF_1RF0RG_1LG0RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15264_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RF_1LF0LG_1RG0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LF_1RF0RG_1LG0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
