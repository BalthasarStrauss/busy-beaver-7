(* SBC7_10192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10192_00 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RB_1RE0LA_0RF0RF_1LG1RA_0LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10192_01 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0LE1LB_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10192_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0LE1LB_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0RE1RB_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10192_03 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0LE1RF_1RB1LC_0RA0LG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0LA0RG_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10192_04 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0RE1LD_1RA1RF_1RC0LA_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=001101 d1a=- *)
Lemma sbc7_10192_05 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_1LE1RF_0LA0RF_0RE0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_1RE1LF_0RA0LF_0LE0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10192_06 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_1RE0LA_0RF0RF_1LG1RA_0LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10192_07 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0RE0LF_1LF1RD_0LA0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0LE0RF_1RF1LD_0RA0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10192_08 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0LE0LG_0RE1LF_0LA0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0RE0RG_0LE1RF_0RA0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10192_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0LE1RC_0RE1LF_0LA0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0RE1LC_0LE1RF_0RA0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10192_10 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0LE1RC_0RE1LF_0LA0LD_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0RE1LC_0LE1RF_0RA0RD_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10192_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0LE1RE_0RE1LF_0LA0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0RE1LE_0LE1RF_0RA0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10192_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0RE0LE_0LF1LF_0LA0RD_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0LE0RE_0RF1RF_0RA0LD_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10192_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0RE0LF_0LB1LF_0LA0RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0LE0RF_0RB1RF_0RA0LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10192_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0RE0LF_0LB1LF_0LA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0LE0RF_0RB1RF_0RA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
