(* SBC7_7395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7395_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RD_1LA0RF_1RD---_1RG0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1LD_1RA0LF_1LD---_1LG0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7395_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RE_1RE1LF_0RF0RG_1LB0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1LE_1LE1RF_0LF0LG_1RB0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7395_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA0LE_0RF1RG_0LG0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7395_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RC0LD_1LA---_1RF1RD_1RD0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7395_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0LB_0RB1LA_0RF---_1RG0LB_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7395_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0LB_0RB1LA_0RF---_1RG0LB_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7395_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0LE_1RE1LD_1LF0RC_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0LD0RE_1LE1RD_1RF0LC_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7395_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0LE_1RE1LD_1LF0RC_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0LD0RE_1LE1RD_1RF0LC_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7395_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0LG_1RE1LD_1LF0RC_0LB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0LD0RG_1LE1RD_1RF0LC_0RB0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7395_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD0RB_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0LD0LB_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_7395_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LF_1LE1RC_1LF0RB_1RG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RF_1RE1LC_1RF0LB_1LG0RA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_7395_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LF_1RB0RF_1RC0RE_1LB1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_7395_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_1LA0RE_1RF1LA_1RD---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RG_1RA0LE_1LF1RA_1LD---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_7395_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_1LA0RE_1RF1LF_1RD---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RG_1RA0LE_1LF1RF_1LD---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_7395_14 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_1LA1LB_1RF1LA_1RD---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RG_1RA1RB_1LF1RA_1LD---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;0] 15000%N. Qed.
