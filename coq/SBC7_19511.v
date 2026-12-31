(* SBC7_19511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19511_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LD1LF_0LB0RE_1RB1RE_0LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RD1RF_0RB0LE_1LB1LE_0RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19511_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LD1LF_0LB0RE_1RB1RE_0RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RD1RF_0RB0LE_1LB1LE_0LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LF_0LB0RE_1RB1RE_0LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RF_0RB0LE_1LB1LE_0RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LF_0LB0RE_1RB1RE_0RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RF_0RB0LE_1LB1LE_0LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19511_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LG_1LA0LE_0RC0RF_1RE1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RG_1RA0RE_0LC0LF_1LE1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19511_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD0LB_1LC0RE_1RD1LF_0LG---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD0RB_1RC0LE_1LD1RF_0RG---_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_06 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0LB0LC_0LF1RE_0RA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0RB0RC_0RF1LE_0LA0LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_07 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_0LE0LC_1LA0RF_1RE1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_0RE0RC_1RA0LF_1LE1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_08 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_0RE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_0LE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_0RE1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_0LE1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19511_10 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_1LB0LG_---0RF_0RD1RF_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_1RB0RG_---0LF_0LD1LF_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19511_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LG_0LE0LC_1LA0RF_1RE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD1RG_0RE0RC_1RA0LF_1LE1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19511_12 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RA1LD_1LB0LG_---0RF_0RD1RF_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1LA1RD_1RB0RG_---0LF_0LD1LF_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19511_13 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE0LG_0RF0LD_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD---_1LE0RG_0LF0RD_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19511_14 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE0LG_0RF0RA_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD---_1LE0RG_0LF0LA_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
