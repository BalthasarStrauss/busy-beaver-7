(* SBC7_17801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17801_00 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1RE1LF_0RA1LD_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1LE1RF_0LA1RD_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17801_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE0RF_1LA1LG_0RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE0LF_1RA1RG_0LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17801_02 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RA_1LA1LF_1LA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LA_1RA1RF_1RA---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17801_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB1RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17801_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_1RF---_1LC1LB_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_1LF---_1RC1RB_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17801_05 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_1RF---_1LC1LB_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_1LF---_1RC1RB_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17801_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_1LE---_1RB1LG_0RA1RF_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1RD_1RE---_1LB1RG_0LA1LF_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17801_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17801_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0LE_0RF0LA_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0RE_0LF0RA_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17801_09 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0LA_1RE---_1LF0RC_1LB1LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD0RA_1LE---_1RF0LC_1RB1RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17801_10 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1LD_1RE---_1LF0RC_1LB1LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1RD_1LE---_1RF0LC_1RB1RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17801_11 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RA_0LE0LB_0LA0LF_1RA1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LA_0RE0RB_0RA0RF_1LA1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17801_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD0RA_1LE1RA_0LF0LB_1LA0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_0RD0LA_1RE1LA_0RF0RB_1RA0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17801_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LA_1LB1LF_1LC0LB_0LG0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RA_1RB1RF_1RC0RB_0RG0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17801_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LE_0LC---_1LF0LF_0LA0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RE_0RC---_1RF0RF_0RA0LG_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
