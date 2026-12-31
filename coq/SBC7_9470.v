(* SBC7_9470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9470_00 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0LA0LC_1RF0LD_1RG1RC_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9470_01 : ~halts (TM_from_str "1RB1LE_1LC---_1LB1RD_0RC0RE_0LF1LG_1RD0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RB1LD_0LC0LE_0RF1RG_1LD0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9470_02 : ~halts (TM_from_str "1RB1LE_1LC---_1LC1RD_0RC0RE_0LF1LG_1RD0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RC1LD_0LC0LE_0RF1RG_1LD0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9470_03 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0RD_0RF0LE_0LB0LB_1RG1LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD0LD_0LF0RE_0RB0RB_1LG1RF_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9470_04 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0RD_0RF0LE_0LB0RD_1RG1LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD0LD_0LF0RE_0RB0LD_1LG1RF_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9470_05 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0RD_0RF0LE_0LB0RD_1RG1LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD0LD_0LF0RE_0RB0LD_1LG1RF_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9470_06 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0RD_0RF0LE_0LB1RB_1RG1LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD0LD_0LF0RE_0RB1LB_1LG1RF_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9470_07 : ~halts (TM_from_str "1RB1LE_1LC---_1LE0RD_0RG0LB_1RF0RD_0RC0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9470_08 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_0RF0RC_0LA0LB_1RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9470_09 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_0RF0RC_0LA0LG_1RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9470_10 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_0RF0RC_0LA1LE_1RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9470_11 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_0RG0LE_0LA1RF_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9470_12 : ~halts (TM_from_str "1RB1LE_1LC---_1LG1LD_1RA0LC_1RF1RE_1LF1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9470_13 : ~halts (TM_from_str "1RB1LE_1LC---_1LG1LD_1RA0LC_1RF1RE_1RD1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_9470_14 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0LD_1LC1LE_0RC1RF_1LA0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
