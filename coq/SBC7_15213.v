(* SBC7_15213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15213_00 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LF_0RE1LA_1LF1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15213_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RF_1LE1RD_0LC1LF_1LG0LE_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LF_1RE1LD_0RC1RF_1RG0RE_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15213_02 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RG_1LE0RA_1LC0LF_1LE1LG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1010 d1a=1 *)
Lemma sbc7_15213_03 : ~halts (TM_from_str "1RB0RG_1RC0LA_0LC1LD_1LE0LD_1RF1LB_1RD0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_0RC1RD_1RE0RD_1LF1RB_1LD0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [1] [0] [1] [1;0;0;1] [1;0;1;0] [0;1;0;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15213_04 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD1LA_1LE1RF_0LF---_1RC0LC_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15213_05 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0LC_1LE0RA_0LB1LF_0LB1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1LD0RC_1RE0LA_0RB1RF_0RB1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [0;1;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15213_06 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0LE_1LC1RF_1LC0LE_1LA---_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [1] [0] [1] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15213_07 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0RF_1LE0RB_1LC0LE_0RA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15213_08 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD1LF_0RE0LE_1LF1RA_0LC0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15213_09 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD1RE_0RE0LD_1LF1RA_0LC1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15213_10 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RA_1RE0LD_1LF1RC_1LD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_15213_11 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD1LA_0RF1LE_1LF1LC_1RA0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD1RA_0LF1RE_1RF1RC_1LA0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_15213_12 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD1LA_0RF1LE_1LF1LC_1RA0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD1RA_0LF1RE_1RF1RC_1LA0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_15213_13 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RA_0LG0LE_---1LF_1LG1RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LA_0RG0RE_---1RF_1RG1LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F G [0] [1] [0;1;1] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_15213_14 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_1RF0LC_0LE1LF_1LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_1LF0RC_0RE1RF_1RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B C [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [0;1;1] 15000%N. Qed.
