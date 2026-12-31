(* SBC7_17397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17397_00 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LD_1LA0LB_---1LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RD_1RA0RB_---1RF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17397_01 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LF_1RE0LB_1LB1RG_0LD0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1LD1RF_1LE0RB_1RB1LG_0RD0LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17397_02 : ~halts (TM_from_str "1RB0LC_0LA1RG_0LD1LF_1RE---_0RB0LE_1LE0LD_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LG_0RD1RF_1LE---_0LB0RE_1RE0RD_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17397_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LB1RD_1LE1LG_1LA0LF_0LE---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LB_1RB1LD_1RE1RG_1RA0RF_0RE---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_17397_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LA_1RE1LE_1LF0RG_0LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB1RA_1LE1RE_1RF0LG_0RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_17397_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LA_1RE1LE_1LF0RG_0LA1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RB1RA_1LE1RE_1RF0LG_0RA1LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17397_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LF_0RE1LA_1LE1LA_1LG0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RF_0LE1RA_1RE1RA_1RG0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17397_07 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0LF_0RD1RE_1LF0RE_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0RF_0LD1LE_1RF0LE_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17397_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1LA0LA_1LG0RF_1RE1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1RA0RA_1RG0LF_1LE1LF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17397_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RF_1LE---_0LA0LB_1RB1RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LF_1RE---_0RA0RB_1LB1LG_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17397_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1RG_0LE0LA_0RA1LF_1LB1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1LG_0RE0RA_0LA1RF_1RB1RD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17397_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0RB1LE_1RF0RA_0RG0RE_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0LB1RE_1LF0LA_0LG0LE_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17397_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0RB1LE_1RF0RA_1RG0RE_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0LB1RE_1LF0LA_1LG0LE_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17397_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LG0RE_1RF0RG_0LG1LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RG0LE_1LF0LG_0RG1RB_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A G [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17397_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LD_1LE0RF_1LA0LE_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RD_1RE0LF_1RA0RE_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
