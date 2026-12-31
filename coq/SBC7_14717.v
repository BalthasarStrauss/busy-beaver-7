(* SBC7_14717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14717_00 : ~halts (TM_from_str "1RB0RD_0LC0LC_0RF1RD_0RE0LE_1LF1RC_1LA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14717_01 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LA1RD_0RE0LF_1LC0RC_1LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RC_1RA1LD_0LE0RF_1RC0LC_1RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0;1;0] [1] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14717_02 : ~halts (TM_from_str "1RB0RD_0LC0LC_1LG1LD_1RA0RE_---0RF_1RG0LB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RC_1RG1RD_1LA0LE_---0LF_1LG0RB_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14717_03 : ~halts (TM_from_str "1RB0RD_0LC0LD_1LD1RD_0LE0RB_1RG1LF_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RD_1RD1LD_0RE0LB_1LG1RF_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14717_04 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RF0LD_1RE1RG_1LF1LA_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14717_05 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RF1LD_1LE---_0RF0RG_0RA0LB_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14717_06 : ~halts (TM_from_str "1RB0RD_0LC0LF_0RE1LD_1LB0RE_1LF0RB_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_0LE1RD_1RB0LE_1RF0LB_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14717_07 : ~halts (TM_from_str "1RB0RD_0LC0LF_0RE1LD_1LB1LC_1LF0RE_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_0LE1RD_1RB1RC_1RF0LE_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14717_08 : ~halts (TM_from_str "1RB0RD_0LC0LF_0RF0RD_0LE---_1RF0LB_0RG0RC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14717_09 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14717_10 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14717_11 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD1LB_0RE1RG_1LB1RC_0RA1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14717_12 : ~halts (TM_from_str "1RB0RD_0LC0LG_0RE1LD_1LB0RE_1LF0RG_1RA---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_0LE1RD_1RB0LE_1RF0LG_1LA---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14717_13 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14717_14 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RE1LD_1LB1RE_0RD1RF_0LF1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LE1RD_1RB1LE_0LD1LF_0RF1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
