(* SBC7_15194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15194_00 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RA0LD_1LE---_1RF0LF_0LC0RA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0LA0RD_1RE---_1LF0RF_0RC0LA_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15194_01 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RA0LD_1LE---_1RF0LF_0LC0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0LA0RD_1RE---_1LF0RF_0RC0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15194_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RF1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0LF1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15194_03 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RF1LD_1LE0RA_0LB0LC_0LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0LF1RD_1RE0LA_0RB0RC_0RD1LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15194_04 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LB1LD_1RC0LE_0LD---_1RA0LG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RB1RD_1LC0RE_0RD---_1LA0RG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15194_05 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE0LD_0RB---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE0RD_0LB---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15194_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE0LD_0RB---_1RF1LF_0LC0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE0RD_0LB---_1LF1RF_0RC0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15194_07 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LE---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RE---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15194_08 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LE---_1RF1LF_0LC0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RE---_1LF1RF_0RC0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15194_09 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15194_10 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF0RD_---0RE_0LB1LG_0RD0LE_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF0LD_---0LE_0RB1RG_0LD0RE_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15194_11 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15194_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA0LD_1LE1LF_0RB---_1LB0LA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA0RD_1RE1RF_0LB---_1RB0RA_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15194_13 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LD1LC_1RD1RE_0RF0RA_---0LB_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15194_14 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LD1LC_1RD1RE_0RF0RA_---0LB_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
