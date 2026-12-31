(* SBC7_19513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19513_00 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD---_1RD0LE_0LB1RF_0RG0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD---_1LD0RE_0RB1LF_0LG0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19513_01 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD1LE_0LE1LB_1RF---_1LB0RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD1RE_0RE1RB_1LF---_1RB0LG_0LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19513_02 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD1LE_0LE1LB_1RF---_1LD0RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD1RE_0RE1RB_1LF---_1RD0LG_0LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19513_03 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD0LE_1RC---_0LB1RF_0RG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1RD0RE_1LC---_0RB1LF_0LG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_0RE1LB_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_0LE1RB_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_0RE1RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_0LE1LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_0RE1RB_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_0LE1LB_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19513_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1LE0RE_1RD0LF_0RB---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_1RE0LE_1LD0RF_0LB---_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19513_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1LE0RE_1RD1LF_1RB---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_1RE0LE_1LD1RF_1LB---_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LE_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0RE_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RG_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LG_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE1LE_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE1RE_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0LE_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0RE_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19513_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RE_1LF1RD_0LG---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LE_1RF1LD_0RG---_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19513_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_0LF1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_0RF1LG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
