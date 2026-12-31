(* SBC7_11872.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11872) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11872_00 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1RE0LA_0RA1RA_0RD0RG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11872_01 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1RE0LG_0RA0RA_1RG0RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11872_02 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LD_1LE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11872_03 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LD_1RE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11872_04 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LB0RF_1RF0LC_1LC0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11872_05 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG0LA_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11872_06 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG0LA_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11872_07 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG0LG_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11872_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG1LG_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11872_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LF1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RF1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11872_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1RD_0RE1LA_0LF0RG_1RG0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11872_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0RD_1RE0LC_0LA0RE_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RF0LD_1LE0RC_0RA0LE_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11872_12 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11872_13 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1RE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11872_14 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0LD_0LE1LD_1RC1RF_1RC0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
