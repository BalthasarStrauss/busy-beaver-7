(* SBC7_1588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_1588_00 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF0LA_1RD1LG_0RA0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF0RA_1LD1RG_0LA0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1588_01 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF0LA_1RD1LG_0RG0LD_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF0RA_1LD1RG_0LG0RD_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1588_02 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF0LA_1RD1LG_0RG0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF0RA_1LD1RG_0LG0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1588_03 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF0LA_1RD1LG_1LD0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF0RA_1LD1RG_1RD0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1588_04 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF1LA_1RD1LF_1LG0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF1RA_1LD1RF_1RG0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1588_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RF0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1588_06 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RF0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1588_07 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0LD_1LE1LF_1LC0RF_0RG1RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RF0RD_1RE1RF_1RC0LF_0LG1LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1588_08 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0RD_0RG1LE_0RA0RC_1RD1RB_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1588_09 : ~halts (TM_from_str "1RB0LB_1LC---_0LG0LD_1RE1LE_0RF1LC_1LG0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RG0RD_1LE1RE_0LF1RC_1RG0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1588_10 : ~halts (TM_from_str "1RB0LB_1LC---_0LG0LD_1RE1LE_0RF1RC_1LG0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RG0RD_1LE1RE_0LF1LC_1RG0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1588_11 : ~halts (TM_from_str "1RB0LB_1LC---_0LG0RD_1LE0RE_1LF0LA_1RC0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RG0LD_1RE0LE_1RF0RA_1LC0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1588_12 : ~halts (TM_from_str "1RB0LB_1LC---_0RA0LD_0LE1LD_1RE1RF_1RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1588_13 : ~halts (TM_from_str "1RB0LB_1LC---_0RA0RD_1RE0RE_0LF1RC_0LG1LF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1588_14 : ~halts (TM_from_str "1RB0LB_1LC---_0RE1LD_0LE1LD_1RE1RF_0RA0RG_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
