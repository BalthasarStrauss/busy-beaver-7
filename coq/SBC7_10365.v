(* SBC7_10365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10365_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LD_1RF1RB_1LA1LB_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RD_1LF1LB_1RA1RB_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10365_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LF_0RF1RE_1RB1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RF_0LF1LE_1LB1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10365_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LF_1RF1RB_1LA1LB_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RF_1LF1LB_1RA1RB_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10365_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LF_1RF1RB_1LA1LB_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RF_1LF1LB_1RA1RB_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10365_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1RF_0LA1RB_0LC0RB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1LF_0RA1LB_0RC0LB_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10365_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LA1LD_1RF1RB_1LA1LB_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RA1RD_1LF1LB_1RA1RB_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10365_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_---0LE_0LA1RF_0RB0LC_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_---0RE_0RA1LF_0LB0RC_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10365_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_---0LE_0LA1RF_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_---0RE_0RA1LF_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10365_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_---0LE_0LA1RF_0RB0LC_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_---0RE_0RA1LF_0LB0RC_0RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10365_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_0RB0LE_0LA1RF_0LC---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_0LB0RE_0RA1LF_0RC---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10365_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10365_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10365_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0RC_0RF1LG_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RC_1RA0LC_0LF1RG_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10365_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0RC_0RF1RD_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RC_1RA0LC_0LF1LD_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10365_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA1LA_0RF1LG_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RC_1RA1RA_0LF1RG_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
