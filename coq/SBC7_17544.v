(* SBC7_17544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17544_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LA_0RE1LB_1LF0RC_0LG---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RA_0LE1RB_1RF0LC_0RG---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E G C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17544_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RA1RE_1LC0RA_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LA1LE_1RC0LA_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17544_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LA1RG_1LF0RD_0LD1LB_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1RD_1RA1LG_1RF0LD_0RD1RB_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17544_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA1LD_1LA0RC_1LB0RD_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA1RD_1RA0LC_1RB0LD_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17544_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD0RC_1LA0LC_0RF---_1LE0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD0LC_1RA0RC_0LF---_1RE0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17544_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RE_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LE_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17544_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD1LC_1LA---_1RF0LD_0LG0RE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RD1RC_1RA---_1LF0RD_0RG0LE_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17544_07 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17544_08 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17544_09 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LG_1LA1RB_1LG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RG_1RA1LB_1RG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17544_10 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RD0RB_1RE1LB_1LA1RC_1LD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0LD0LB_1LE1RB_1RA1LC_1RD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17544_11 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LF0LD_0RE1RD_1RF---_0RB1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LA_1RF0RD_0LE1LD_1LF---_0LB1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17544_12 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA1RD_0RE0RE_0RC1LG_1LE1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA1LD_0LE0LE_0LC1RG_1RE1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17544_13 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RE_1LD1LE_0LA0LA_0LG0LB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LE_1RD1RE_0RA0RA_0RG0RB_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00001 d1=01101 d1a=011 *)
Lemma sbc7_17544_14 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1LC_1LE1LA_1LC0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1RC_1RE1RA_1RC0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [0] [1] [1;1] [1] [0;0;0;0;1] [0;1;1;0;1] [1;1;1;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.
