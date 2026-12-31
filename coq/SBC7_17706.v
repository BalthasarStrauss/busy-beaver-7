(* SBC7_17706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17706_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RD_0LF0RE_0RC1LC_1LG---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LD_0RF0LE_0LC1RC_1RG---_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17706_01 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1LE_0LA1LD_---0RB_1LF0RG_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD1RE_0RA1RD_---0LB_1RF0LG_0LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17706_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0LC_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0RC_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17706_03 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD0RE_1RE1LB_1LA1RF_0RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD0LE_1LE1RB_1RA1LF_0LD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17706_04 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LA_1RF1LB_1LD0RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RA_1LF1RB_1RD0LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17706_05 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1LF_1LA1RF_1LC0RD_0LG1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1RF_1RA1LF_1RC0LD_0RG1RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17706_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1LF_1LA1RF_1LF0RD_0LG1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1RF_1RA1LF_1RF0LD_0RG1RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17706_07 : ~halts (TM_from_str "1RB0LC_0LA1LD_0RD---_0RE0LB_1RF0LG_1LG0RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_0LD---_0LE0RB_1LF0RG_1RG0LE_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17706_08 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LD1LF_1RE1LB_---1RC_1RE0RG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_1RD1RF_1LE1RB_---1LC_1LE0LG_1RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17706_09 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LF_1LA0LB_---1RF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RF_1RA0RB_---1LF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17706_10 : ~halts (TM_from_str "1RB0LC_0LA1LF_0RD---_1RE1LG_1LB0RA_1LD0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_0LD---_1LE1RG_1RB0LA_1RD0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17706_11 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD0RG_1LE1RA_1LF0LE_0LG0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_1LD0LG_1RE1LA_1RF0RE_0RG0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17706_12 : ~halts (TM_from_str "1RB0LC_0LA1RG_0LD1LF_1RE---_0RB0LE_1LE0LD_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LG_0RD1RF_1LE---_0LB0RE_1RE0RD_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17706_13 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LD1LB_1LE0RF_0RD---_1LG1RF_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_1RD1RB_1RE0LF_0LD---_1RG1LF_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17706_14 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LA1LD_1RB0LF_0RF---_1LE0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_0RA1RD_1LB0RF_0LF---_1RE0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
