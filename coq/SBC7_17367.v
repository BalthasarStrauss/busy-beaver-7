(* SBC7_17367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17367_00 : ~halts (TM_from_str "1RB0LG_0LC0LC_1LA1RD_0RE---_1LB0RF_1RE0LB_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RC_1RA1LD_0LE---_1RB0LF_1LE0RB_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17367_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RB_0RF---_1LB1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LB_0LF---_1RB1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17367_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_1LE0RC_0RB0LB_1LC1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA0RD_1RE0LC_0LB0RB_1RC1LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17367_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RB0LD_0RE---_1LA1LE_1LG0RC_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LB0RD_0LE---_1RA1RE_1RG0LC_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17367_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0LA_1RE---_1LF0RC_1LB0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD0RA_1LE---_1RF0LC_1RB0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17367_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1LD_1RE---_1LF0RC_1LB0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1RD_1LE---_1RF0LC_1RB0RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17367_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1LC_0RE0RB_1LA0LG_1LE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1RC_0LE0LB_1RA0RG_1RE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17367_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LE1LA_0RD0LF_0LC1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RE1RA_0LD0RF_0RC1LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17367_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_0RA1LE_1LF0LA_1LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_0LA1RE_1RF0RA_1RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17367_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0LD_0LE---_1LF0RC_1RG0LB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LA0RD_0RE---_1RF0LC_1LG0RB_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17367_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1RD_0LF1LE_1LD0RC_---1LC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1LD_0RF1RE_1RD0LC_---1RC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17367_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RA0LC_1RE0LD_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LA0RC_1LE0RD_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17367_12 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17367_13 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RG---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LG---_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17367_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_1RE1LA_0LE1RF_0RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_1LE1RA_0RE1LF_0LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.
