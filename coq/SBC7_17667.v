(* SBC7_17667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17667_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG0RE_1LB---_0LC0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG0LE_1RB---_0RC0LA_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17667_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG0RE_1LF---_0LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG0LE_1RF---_0RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17667_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LD_0RE1LB_1LB0RB_0LG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RD_0LE1RB_1RB0LB_0RG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17667_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA0RD_1LA0LC_1RD0RA_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA0LD_1RA0RC_1LD0LA_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17667_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA1LD_1LA0RC_1LF0RD_0LD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA1RD_1RA0LC_1RF0LD_0RD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_17667_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE0RD_1RC0LB_0LG1LF_0LB---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1RE0LD_1LC0RB_0RG1RF_0RB---_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17667_06 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RG0LD_1LE---_1RF1LC_1LC0RB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LG0RD_1RE---_1LF1RC_1RC0LB_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17667_07 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RG0RD_1RE0LG_1LA1RB_1LD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0LG0LD_1LE0RG_1RA1LB_1RD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17667_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE1LG_1LC1LF_1LD0LB_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE1RG_1RC1RF_1RD0RB_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17667_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RB_0RA1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LB_0LA1RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17667_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0RF_1LE0RF_---1LF_0LB0LA_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0LF_1RE0LF_---1RF_0RB0RA_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B A [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17667_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA0LC_0RA---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA0RC_0LA---_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17667_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA1LC_0RA---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA1RC_0LA---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17667_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA1LC_0RA---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA1RC_0LA---_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17667_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0LG_0RA1LC_0RG---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0RG_0LA1RC_0LG---_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
