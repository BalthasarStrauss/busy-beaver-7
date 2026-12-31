(* SBC7_17475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RF_1RA1LF_0LA1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LF_1LA1RF_0RA1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17475_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1LF_0RE1RB_1LB1RD_0LB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1LD1RF_0LE1LB_1RB1LD_0RB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17475_02 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RF_0LE1RB_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LF_0RE1LB_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17475_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE0RF_0RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE0LF_0LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_1RG1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_1LG1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RG_1RA1LF_0LA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LG_1LA1RF_0RA1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_0RG1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_0LG1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1RG1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1LG1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17475_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RG_1LB0LE_---1LF_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LG_1RB0RE_---1RF_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17475_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RA_1RB0LE_1LF1LG_0LD1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LA_1LB0RE_1RF1RG_0RD1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17475_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE---_0RA1LF_0LG0LA_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE---_0LA1RF_0RG0RA_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17475_12 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RB1RD_1LE0RA_0LC0LF_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LB1LD_1RE0LA_0RC0RF_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_17475_13 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1LD_1LE1LF_1RD0LA_1RG1RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LF1RD_1RE1RF_1LD0RA_1LG1LA_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17475_14 : ~halts (TM_from_str "1RB0LD_1LC---_1LE1RA_1LG0RB_0RF0RC_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1RE1LA_1RG0LB_0LF0LC_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.
