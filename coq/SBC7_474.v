(* SBC7_474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_474_00 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE1LF_0RD1LC_0LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE1RF_0LD1RC_0RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_474_01 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE1LF_1LA1LC_0LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE1RF_1RA1RC_0RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_474_02 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE1LF_1RD1LC_0LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE1RF_1LD1RC_0RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_474_03 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1LG_1RE1RG_1RB0LF_1LA1LE_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_04 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RG_0LE0RA_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LG_0RE0LA_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_05 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RG_0LE0RA_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LG_0RE0LA_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_06 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RG_0LE0RE_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LG_0RE0LE_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_07 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RG_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LG_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_474_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RG_1RE1LF_1LD1RE_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LG_1LE1RF_1RD1LE_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_09 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_10 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RB_1RE1LG_0RF0LC_1LC1RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_474_11 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RE_0RE0LF_1LF0RF_0LG1LA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LE_0LE0RF_1RF0LF_0RG1RA_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_474_12 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RE_1RE1LG_1RF0LF_1LG1RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_474_13 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0LE_1LE1RG_0LF0RB_1RC0LC_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_474_14 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0LF_1RE0LA_1LC1RA_0LG0RB_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
