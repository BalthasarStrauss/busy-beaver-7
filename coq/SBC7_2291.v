(* SBC7_2291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2291_00 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2291_01 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2291_02 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LF0RD_---1RE_1LA0RA_1RF0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1RF0LD_---1LE_1RA0LA_1LF0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2291_03 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LF1RD_---0LE_0LA0RF_1RG1RB_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1RF1LD_---0RE_0RA0LF_1LG1LB_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2291_04 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RF0LD_1LE0RA_1LF1LC_0RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1LF0RD_1RE0LA_1RF1RC_0LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2291_05 : ~halts (TM_from_str "1RB0LC_1LC1LE_---0LD_1RA0LA_1RG0RF_0RA1RE_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_2291_06 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LA0LD_1RA1LA_1RG0RF_---0RE_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0000 d1a=001 *)
Lemma sbc7_2291_07 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LC_1RE1LB_0RF1RA_1RE0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD0RC_1LE1RB_0LF1LA_1LE0LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;0;0;0] [1;0;1;0] [0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0000 d1a=001 *)
Lemma sbc7_2291_08 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LC_1RE1LB_0RF1RA_1RE0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD0RC_1LE1RB_0LF1LA_1LE0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;0;0;0] [1;0;1;0] [0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2291_09 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LD_1RA0LA_0RG0RF_---1RE_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2291_10 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LD_1RA0LA_1RD0RF_1RB1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2291_11 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD1LB_1LE1LG_1RF---_0RB0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD1RB_1RE1RG_1LF---_0LB0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2291_12 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LE1RD_---0LA_1RF1LB_0RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RE1LD_---0RA_1LF1RB_0LB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2291_13 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LE1RD_---0LA_1RF1LB_0RB0LG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RE1LD_---0RA_1LF1RB_0LB0RG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2291_14 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LF1RD_0RG0LB_0RA---_1RD1LG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RF1LD_0LG0RB_0LA---_1LD1RG_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
