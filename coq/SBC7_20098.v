(* SBC7_20098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20098_00 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RD_0LE0LF_1RB1LC_0RE0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LE0RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20098_01 : ~halts (TM_from_str "1RB1RC_1LA---_0RE0RD_1RC0RA_1RF0LG_0LG1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20098_02 : ~halts (TM_from_str "1RB1RC_1LA---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20098_03 : ~halts (TM_from_str "1RB1RC_1LA---_1LD0RD_1RE0LF_1RC0RG_0LA0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20098_04 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0RD_1RC0RE_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RE0LD_1LC0LE_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20098_05 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LD_0LG1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20098_06 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LE_0LG1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20098_07 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LF_0LG1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20098_08 : ~halts (TM_from_str "1RB1RC_1LA---_1LG1RD_1LE0RA_1RC1LF_0LE1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RG1LD_1RE0LA_1LC1RF_0RE1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20098_09 : ~halts (TM_from_str "1RB1RC_1LA---_1RE1RD_1LE0RA_1RC1LF_0LE1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LE1LD_1RE0LA_1LC1RF_0RE1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20098_10 : ~halts (TM_from_str "1RB1RC_1LA---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20098_11 : ~halts (TM_from_str "1RB1RC_1LA0LA_0RD1RD_0RE0LF_1LB0RA_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20098_12 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF0LB_0LE0LG_1RC1LF_1LD0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF0RB_0RE0RG_1LC1RF_1RD0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20098_13 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD0RD_0LE0LG_1RF1LC_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_20098_14 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RA1RD_0RB0RA_---1LF_1LG0LE_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
