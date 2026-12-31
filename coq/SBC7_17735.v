(* SBC7_17735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17735_00 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RG_0LE0LA_1LF0LB_1LB---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LG_0RE0RA_1RF0RB_1RB---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17735_01 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD1RE_1LE0LA_0RG0LB_1LB---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1LD1LE_1RE0RA_0LG0RB_1RB---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17735_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD0RA_1RB---_1LF1RE_1LG1LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD0LA_1LB---_1RF1LE_1RG1RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17735_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RB_0LB---_0LA1LG_0LG0RE_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LB_0RB---_0RA1RG_0RG0LE_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17735_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE---_0RB1LA_1LG0LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE---_0LB1RA_1RG0RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17735_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1LA_---1LA_1LG0LD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1RA_---1RA_1RG0RD_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17735_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_0RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_0LG0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17735_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17735_08 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0RD_1LE0RE_0LF0RE_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0LD_1RE0LE_0RF0LE_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17735_09 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0RD_1LE0RE_0LF1LG_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0LD_1RE0LE_0RF1RG_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17735_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_1RC0LE_1LA0RA_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_1LC0RE_1RA0LA_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17735_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LE1LD_1RC0LE_1LA0RF_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1RE1RD_1LC0RE_1RA0LF_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_17735_12 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0LB_1RE1LE_1LF0RG_0LG0LA_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LD0RB_1LE1RE_1RF0LG_0RG0RA_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17735_13 : ~halts (TM_from_str "1RB0LF_1LC---_0RG1LD_0LE1RF_0RF0LC_1RC1LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LG1RD_0RE1LF_0LF0RC_1LC1RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17735_14 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
