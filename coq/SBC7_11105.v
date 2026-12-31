(* SBC7_11105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_00 : ~halts (TM_from_str "1RB1RC_1LC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_01 : ~halts (TM_from_str "1RB1RC_1LC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11105_02 : ~halts (TM_from_str "1RB1RC_1LC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_03 : ~halts (TM_from_str "1RB1RC_1LC---_0RE1RD_0LF0RC_1LD0RG_1RG0LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_04 : ~halts (TM_from_str "1RB1RC_1LC---_0RE1RD_0LF0RC_1LD0RG_1RG0LC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11105_05 : ~halts (TM_from_str "1RB1RC_1LC---_0RE1RD_0LF0RC_1LD0RG_1RG0LC_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11105_06 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1LE1LG_1LF1LG_1RG1LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LF0RD_1RE1RG_1RF1RG_1LG1RF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11105_07 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1LE1LG_1RF1LG_1RG1LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LF0RD_1RE1RG_1LF1RG_1LG1RF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_08 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RE0LA_0RA0LA_1RG0RE_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_09 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RE0LA_0RA0LA_1RG0RE_1LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_10 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RE0LA_0RA0LA_1RG0RE_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11105_11 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RE0LA_0RA0LA_1RG0RE_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11105_12 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD1RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11105_13 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD1RA_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11105_14 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0LD_0RC1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
