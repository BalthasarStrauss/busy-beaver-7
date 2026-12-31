(* SBC7_19898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19898_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LA0RD_0RB0LE_1RD---_0LA0LG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RA0LD_0LB0RE_1LD---_0RA0RG_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19898_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1RD_---0RB_1LD1LF_0LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1LD_---0LB_1RD1RF_0RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19898_02 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1RD_---0RB_1LD1LF_0LA0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1LD_---0LB_1RD1RF_0RA0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19898_03 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1RD_0LA0RB_---1LF_0LA0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1LD_0RA0LB_---1RF_0RA0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19898_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1RD_0LE0RB_---1LF_0LA0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1LD_0RE0LB_---1RF_0RA0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19898_05 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RD0LB_1LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19898_06 : ~halts (TM_from_str "1RB1LF_1LC1RC_0LD0RC_1RE1LA_0RB---_1LG0LC_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0RD0LC_1LE1RA_0LB---_1RG0RC_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19898_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0LE0RD_1LD0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0RE0LD_1RD0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19898_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0LE0RD_1LD0RA_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0RE0LD_1RD0LA_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19898_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0LE0RD_1LD0RA_0LC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0RE0LD_1RD0LA_0RC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19898_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LB0RE_1RB1LF_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RB0LE_1LB1RF_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19898_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_---1LD_0LG0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_---1RD_0RG0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19898_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_0LB1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_0RB1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19898_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_0LC1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_0RC1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19898_14 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_0LG1RD_0LD0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_0RG1LD_0RD0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
