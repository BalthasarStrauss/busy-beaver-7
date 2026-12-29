(* SBC7_7262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7262_00 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LG_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RG_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7262_01 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0RG_1LE0LF_1LF0LD_0LA1LE_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0LG_1RE0RF_1RF0RD_0RA1RE_0LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7262_02 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0LF_0RE0LA_1LF0RF_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0LD0RF_0LE0RA_1RF0LF_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7262_03 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0LG_1LE1RF_0LF0RA_1RC1RG_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7262_04 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0LG_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0LD0RG_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7262_05 : ~halts (TM_from_str "1RB1LB_0RC---_1LB0LD_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RB0RD_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7262_06 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LC_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7262_07 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LF_0RE0LA_1LF0RF_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0RF_0LE0RA_1RF0LF_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7262_08 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC1LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC1RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7262_09 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC1LC_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC1RC_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7262_10 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_0LE1RG_1RB0LF_1LC0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_0RE1LG_1LB0RF_1RC0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7262_11 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_0LE1RG_1RB0LF_1LC0RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_0RE1LG_1LB0RF_1RC0LE_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7262_12 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_0LE1RG_1RB0LF_1LC1LC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_0RE1LG_1LB0RF_1RC1RC_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_7262_13 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RA_1LE1RD_0LF1RF_1RB0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LA_1RE1LD_0RF1LF_1LB0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7262_14 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RD_0LE1LB_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
