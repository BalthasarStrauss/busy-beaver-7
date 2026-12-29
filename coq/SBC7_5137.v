(* SBC7_5137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5137_00 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1LD_1RF0LD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5137_01 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1LD_1RF0LD_1RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5137_02 : ~halts (TM_from_str "1RB0RC_0LC---_0RG0RD_0LE0RA_1RF0LF_0RG1LD_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5137_03 : ~halts (TM_from_str "1RB0RC_0LC---_0RG1LD_0LE0RA_1RF0LC_0RG1RB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5137_04 : ~halts (TM_from_str "1RB0RC_0LC---_0RG1LD_1RE0RA_1LE0LF_1RC0LD_0LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5137_05 : ~halts (TM_from_str "1RB0RC_0LC---_0RG1RD_0LE0RA_1RF0LF_0RG1LD_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5137_06 : ~halts (TM_from_str "1RB0RC_0LC---_1LE0RD_1RE1LA_1LF0RG_1RC0LF_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5137_07 : ~halts (TM_from_str "1RB0RC_0LC---_1LE1RD_0RE0RB_1LF0RG_1RA0RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5137_08 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0LD_1LE1RG_0LC1LF_0RG0RD_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5137_09 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_0RE0LG_0LF1LG_1LG0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_0LE0RG_0RF1RG_1RG0RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_5137_10 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_0RE0LG_1LC1LG_1LG0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_0LE0RG_1RC1RG_1RG0RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5137_11 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_1RE0LG_0RB0RC_1LG0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_1LE0RG_0LB0LC_1RG0RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5137_12 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_0RE0RA_1RC0LB_0LG1LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5137_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RD0LD_1LE0RG_1LF1LD_1RD0LA_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LD0RD_1RE0LG_1RF1RD_1LD0RA_0LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5137_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RD0LD_1LE0RG_1RA0LF_1LE0RB_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
