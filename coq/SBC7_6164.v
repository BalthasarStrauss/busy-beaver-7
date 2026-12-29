(* SBC7_6164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6164_00 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1RE1RA_0LA0LF_1LD1LG_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6164_01 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1RE1RA_0LA1LG_1LD0LE_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6164_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_0RE0LD_1LF1RD_0LG0LF_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_0LE0RD_1RF1LD_0RG0RF_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6164_03 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0LA_0LF0LB_1RG0LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE0RA_0RF0RB_1LG0RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6164_04 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RD_0LE1RF_1RB1LC_0LG0LA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LD_0RE1LF_1LB1RC_0RG0RA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6164_05 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RD_0LE1RF_1RB1LC_1LA0LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LD_0RE1LF_1LB1RC_1RA0RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6164_06 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1LE0RE_1RA1LF_0LG1RG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1RE0LE_1LA1RF_0RG1LG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_6164_07 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RD_0LE0RA_1RB0LF_1LG1RG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LD_0RE0LA_1LB0RF_1RG1LG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6164_08 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE0RF_0RG1RF_1LA0LC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6164_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE0RG_1RF1LD_0LA0LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6164_10 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE1RA_0RG1RF_0LF1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6164_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RG_0LE0RA_1RF0LF_0RC1LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6164_12 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RG_0LE1LB_1RF1LD_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6164_13 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RG_0LE1RG_1RF1LD_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6164_14 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0RE1LA_1LF1RC_0LC0RD_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
