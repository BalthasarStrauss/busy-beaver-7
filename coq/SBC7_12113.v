(* SBC7_12113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12113_00 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0LG_0RG0LA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12113_01 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0LG_0RG0LC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12113_02 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0LG_0RG0LD_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12113_03 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0LG_0RG0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12113_04 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0LG_1LA0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12113_05 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0RB_0RG1RE_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12113_06 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LC_0RA0RB_0RG1RE_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12113_07 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LE_1RF1LC_0LA1LD_1LE1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RE_1LF1RC_0RA1RD_1RE1LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_12113_08 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LG_1RF1LE_1RG0RA_0RE0LA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RG_1LF1RE_1LG0LA_0LE0RA_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_12113_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LG_1RF1LE_1RG0RA_0RE0RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RG_1LF1RE_1LG0LA_0LE0LE_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_12113_10 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LG_1RF1LE_1RG0RA_1LA0RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RG_1LF1RE_1LG0LA_1RA0LE_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12113_11 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LE0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12113_12 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LF0LE_0LA1LE_1RD0RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12113_13 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LF0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12113_14 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1RB0LE_0LA1LE_1RD0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
