(* SBC7_19211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19211_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19211_01 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA---_0RE0RA_0LF0LD_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19211_02 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RC_1RE---_1LF1RG_1RB0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19211_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD---_0RE0RA_1LF0LE_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19211_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19211_05 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1LC_1LE0RA_1LF0LE_1LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1RC_1RE0LA_1RF0RE_1RA0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19211_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RG_1RE0LD_1LC1RF_1LC0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19211_07 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD---_1LE---_1LA1RF_0RA1LF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19211_08 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD---_0LE0LB_1RA0LF_0LD1LA_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19211_09 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD---_0LE1RA_1RA0LF_0LD1LA_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19211_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD0LB_1LE---_1RC1LF_0RA0LF_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19211_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RB_1LE---_1LF0RC_1RE0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C E [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19211_12 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RB_1LE0RE_1RC0LB_1RA1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19211_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RE_0LE0RA_1RB0LB_0LF1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19211_14 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RE_0LE0RA_1RB0LB_0LG---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
