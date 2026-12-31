(* SBC7_17732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17732_00 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_0LA0LA_0LB1LC_1LA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_0RA0RA_0RB1RC_1RA1LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17732_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RA_1LA1RG_1LF1LB_0LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LA_1RA1LG_1RF1RB_0RA0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17732_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LA_1LD1LA_1LC1LF_1LG0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD1RA_1RD1RA_1RC1RF_1RG0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17732_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17732_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1LF_1LG1LA_1LF---_0RG1LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD1RF_1RG1RA_1RF---_0LG1RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17732_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1LE1LD_1RB0LC_---0RA_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1RE1RD_1LB0RC_---0LA_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17732_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17732_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0LD_1LG1LD_1RB0RF_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0RD_1RG1RD_1LB0LF_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17732_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RG_1LF1LA_1LC---_1RB0LC_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LG_1RF1RA_1RC---_1LB0RC_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17732_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LA0LF_1LD1LD_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RA0RF_1RD1RD_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17732_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0LF1LB_1LC0LB_0LG---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LD_0RF1RB_1RC0RB_0RG---_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17732_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0LA_0LB0LG_---0RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0RA_0RB0RG_---0LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17732_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_0LG0RE_0LD0LF_0RC---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LB_0RG0LE_0RD0RF_0LC---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17732_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RF_1LA1LD_1RG1LC_---1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0LF_1RA1RD_1LG1RC_---1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17732_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LE_1LD1LC_1LA0RA_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RE_1RD1RC_1RA0LA_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
