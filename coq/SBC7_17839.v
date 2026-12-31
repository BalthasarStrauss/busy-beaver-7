(* SBC7_17839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17839_00 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA1RD_0RE0LC_0RC1LG_1LE1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA1LD_0LE0RC_0LC1RG_1RE1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17839_01 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LD_1RE0LA_0RB1LA_1LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RD_1LE0RA_0LB1RA_1RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17839_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1LC_1LE0RB_1LA0LF_0LG---_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD1RC_1RE0LB_1RA0RF_0RG---_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17839_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA1LC_0RG---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA1RC_0LG---_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17839_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1LE0RG_1LA0LE_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD---_1RE0LG_1RA0RE_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17839_05 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA---_0RA0LE_0LG0LD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA---_0LA0RE_0RG0RD_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17839_06 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA---_0RA0LE_0LG0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA---_0LA0RE_0RG0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17839_07 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RB_---1LA_0LG0LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LB_---1RA_0RG0RD_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17839_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RB_---1LA_1LG0LD_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LB_---1RA_1RG0RD_1LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17839_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1LC_1LE0RB_1LB0LF_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD1RC_1RE0LB_1RB0RF_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17839_10 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1RB_1LE---_1LA0LA_0RD0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1LB_1RE---_1RA0RA_0LD0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17839_11 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_0RE1LA_---1LC_1LG0LD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_0LE1RA_---1RC_1RG0RD_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17839_12 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RA0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LA0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17839_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0LF1LE_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0RF1RE_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17839_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1LG_---1LA_1LG0LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1RG_---1RA_1RG0RD_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
