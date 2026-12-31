(* SBC7_14649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14649_00 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RF1LD_0LE0RB_1RC0LC_1LD1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14649_01 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LB_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RB_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14649_02 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LB_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RB_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14649_03 : ~halts (TM_from_str "1RB0RC_1LB0LC_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14649_04 : ~halts (TM_from_str "1RB0RC_1LB0LC_1LA1LD_1RE0LE_0LG0RF_0RA---_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1RA1RD_1LE0RE_0RG0LF_0LA---_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [0] [1] [0;1] [1] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14649_05 : ~halts (TM_from_str "1RB0RC_1LB0LC_1LD0RG_1LE---_0LF1LD_0LG0LC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1RD0LG_1RE---_0RF1RD_0RG0RC_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_14649_06 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_---1RA_0LA0LG_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_---1LA_0RA0RG_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_14649_07 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_0LA1RA_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_0RA1LA_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_14649_08 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_0LA1RA_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_0RA1LA_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_14649_09 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_0RC1RA_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_0LC1LA_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14649_10 : ~halts (TM_from_str "1RB0RC_1LB1LC_0LD0LE_0RD1LA_1RF0LG_0RA---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_0RD0RE_0LD1RA_1LF0RG_0LA---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14649_11 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LG_0LE0RF_1RC---_0RB1RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RG_0RE0LF_1LC---_0LB1LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14649_12 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LG_1LE0RF_0RD---_0RB1RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RG_1RE0LF_0LD---_0LB1LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14649_13 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LG_1LE0RF_0RF---_0RB1RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RG_1RE0LF_0LF---_0LB1LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_14649_14 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RA1RD_0LA1LE_0LD0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LA1LD_0RA1RE_0RD0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
