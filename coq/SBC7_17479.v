(* SBC7_17479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17479_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LG_1LE1LF_1RD0LB_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD0RG_1RE1RF_1LD0RB_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00001 d1=01101 d1a=011 *)
Lemma sbc7_17479_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LC1LD_1RF0LE_1LA0LG_0RA---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RC1RD_1LF0RE_1RA0RG_0LA---_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [0] [1] [1;1] [1] [0;0;0;0;1] [0;1;1;0;1] [1;1;1;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17479_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RG_0LG1LE_1LB1LF_0RC---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LG_0RG1RE_1RB1RF_0LC---_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_0RB---_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_0LB---_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LA_0LC1RC_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RA_0RC1LC_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_1LF1LE_1RC1LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LE_1RF1RE_1LC1RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17479_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RE_1LG1RE_0RB0LC_0LA---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LE_1RG1LE_0LB0RC_0RA---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LB_0LG0LF_0RE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RB_0RG0RF_0LE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17479_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LC_1LG0LF_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RC_1RG0RF_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17479_09 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_10 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC1RE_0LF1RB_1RA1LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC1LE_0RF1LB_1LA1RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_11 : ~halts (TM_from_str "1RB0LE_0LC0LE_1LB0RD_1RC0RG_1LF0LA_1RC1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1RB0LD_1LC0LG_1RF0RA_1LC1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_12 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF---_0RB1LA_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF---_0LB1RA_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_13 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF---_1RC1RD_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF---_1LC1LD_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17479_14 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1LF1LD_0RE1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1RF1RD_0LE1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
