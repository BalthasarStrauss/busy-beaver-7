(* SBC7_5242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1LF_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1LD1RG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE0RA_1RC0LC_1LD1RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_0LE1LF_1RC0LC_1LD1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_5242_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1LD_1RE1RA_1LG0LA_1RD1RE_0LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1RD_1LE1LD_1RF0LD_1RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5242_06 : ~halts (TM_from_str "1RB0RC_1LC---_1LF0LD_1LE1RG_0LC1LF_0RG0RD_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5242_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0RD_0RF0LE_1RF1LB_0LG1LC_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA0LD_0LF0RE_1LF1RB_0RG1RC_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5242_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0RD_0RG0LE_1LF1LB_1LD1LF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA0LD_0LG0RE_1RF1RB_1RD1RF_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5242_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0RD_0RG0LE_1LF1LB_1LD1LF_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA0LD_0LG0RE_1RF1RB_1RD1RF_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5242_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_1RG0LE_1LF1LE_1RA0LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_1LG0RE_1RF1RE_1LA0RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5242_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LB_1LF0RE_0LF1LG_1RG1LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RB_1RF0LE_0RF1RG_1LG1RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5242_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0LE1RF_1LB1LF_0RG0LA_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0RE1LF_1RB1RF_0LG0RA_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5242_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0RC_1LE1RG_1RA1LF_0LD0LD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5242_14 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0RC_1LE1RG_1RA1LF_0LD0LG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
