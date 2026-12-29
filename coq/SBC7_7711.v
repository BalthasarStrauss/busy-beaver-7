(* SBC7_7711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7711_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA---_1LE1RB_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA---_1RE1LB_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7711_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LA_1RF1RE_1RG0LB_1RA0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7711_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RF_1RA1RE_---0LC_0RG0RE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7711_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RF_1RG1RE_---0LC_0RG0LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7711_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RG_1RA1RE_---0RF_1LA0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7711_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_1LF1RE_0RF0RD_1LG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_1RF1LE_0LF0LD_1RG---_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7711_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_1LF0RE_0LE1RB_1RG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RF_1RF0LE_0RE1LB_1LG0RA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7711_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_1LF0RE_1LA1RB_1RG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RF_1RF0LE_1RA1LB_1LG0RA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_7711_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_0RA1RE_---1RF_0RA0RD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_0LA1LE_---1LF_0LA0LD_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_7711_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_0RA1RE_---1RF_1LB0RD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_0LA1LE_---1LF_1RB0LD_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_7711_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_0RA1RE_---1RF_1LF0RD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_0LA1LE_---1LF_1RF0LD_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7711_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LE0RE_1LF1RB_0RC1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RE0LE_1RF1LB_0LC1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_7711_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LE0RE_1RF1RB_0LG1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RE0LE_1LF1LB_0RG1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7711_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LE0RE_1RF1RB_0RC1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RE0LE_1LF1LB_0LC1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7711_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF0RE_0LD1RB_1RF1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF0LE_0RD1LB_1LF1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
