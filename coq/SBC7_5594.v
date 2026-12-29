(* SBC7_5594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5594_00 : ~halts (TM_from_str "1RB0RD_1LC---_0RF1LD_0LE0RC_1RC0LC_1LE1RG_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5594_01 : ~halts (TM_from_str "1RB0RD_1LC---_0RF1RD_0LG0RE_0RF1LA_1LD1RG_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5594_02 : ~halts (TM_from_str "1RB0RD_1LC---_0RG1LD_0LE0RF_1RF0LC_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5594_03 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0LB_1RE1LD_0RG1RF_0LA0RE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_5594_04 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0LC_1RE0LA_1RB0RF_0RG1RF_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD0RC_1LE0RA_1LB0LF_0LG1LF_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5594_05 : ~halts (TM_from_str "1RB0RD_1LC---_1LE0RA_1LE1RF_0LF0RG_1RG1RC_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5594_06 : ~halts (TM_from_str "1RB0RD_1LC---_1LE0RA_1LE1RF_0LF0RG_1RG1RD_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=100101 d1a=101 *)
Lemma sbc7_5594_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1LD_1RA0RE_0RC0LB_0LG0LC_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RF1RD_1LA0LE_0LC0RB_0RG0RC_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_5594_08 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1LD_1RA0RE_0RC0LB_1LG0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RF1RD_1LA0LE_0LC0RB_1RG0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5594_09 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1RA_0LE1RE_0RC0LF_1LG0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RF1LA_0RE1LE_0LC0RF_1RG0LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_5594_10 : ~halts (TM_from_str "1RB0RD_1LC---_1LG1LD_1RA0RE_0RF1RA_1RG1LB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RG1RD_1LA0LE_0LF1LA_1LG1RB_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5594_11 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LD_0LE1RE_0RF0LG_1LB1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RD_0RE1LE_0LF0RG_1RB1LA_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5594_12 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LD_0LE1RE_0RF0LG_1LG1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RD_0RE1LE_0LF0RG_1RG1LA_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5594_13 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1RA_0RE1RA_1LE1LF_0LG0LB_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1LA_0LE1LA_1RE1RF_0RG0RB_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_5594_14 : ~halts (TM_from_str "1RB0RD_1LC---_1RC0LD_1LE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
