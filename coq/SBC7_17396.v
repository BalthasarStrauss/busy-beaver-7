(* SBC7_17396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17396_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LD_1RB0RF_0LG1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0RD_1LB0LF_0RG1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17396_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_0RF0LC_0RA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_0LF0RC_0LA1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17396_02 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LF0LD_1LE0RF_1LA0LG_0RA0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LC_0RF0RD_1RE0LF_1RA0RG_0LA0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17396_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_1LA0LB_1LA1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_1RA0RB_1RA1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17396_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1LE1LA_0LF---_0RG0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1RE1RA_0RF---_0LG0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17396_05 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_0RG0LE_0LD0LF_0RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_0LG0RE_0RD0RF_0LE---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17396_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LA_1RF---_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RA_1LF---_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17396_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_1LE1RF_1LC---_1RC0RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_1RE1LF_1RC---_1LC0LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_17396_08 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RF_1LE---_1LA0LG_1RE0RF_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LF_1RE---_1RA0RG_1LE0LF_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17396_09 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1LG_1RE0LE_1LF0RF_1RB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1LD1RG_1LE0RE_1RF0LF_1LB1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17396_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LB_1RF0RE_1LA0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RB_1LF0LE_1RA0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17396_11 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LD1LE_0RC1LB_1RF0RG_---1RC_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_1RD1RE_0LC1RB_1LF0LG_---1LC_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17396_12 : ~halts (TM_from_str "1RB0LC_0LA1LF_0RD---_1RE1LG_1LB0RA_1LD0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_0LD---_1LE1RG_1RB0LA_1RD0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17396_13 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RG0RF_0LE---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LG0LF_0RE---_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17396_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LG_1LA0LB_1LB0RF_1RD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RG_1RA0RB_1RB0LF_1LD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
