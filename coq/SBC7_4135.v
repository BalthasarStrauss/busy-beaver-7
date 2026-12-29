(* SBC7_4135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4135_00 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LF_1RE1LC_1RF0RE_1LD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4135_01 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LG_1LE0RD_0RF1LE_1RB0RA_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_4135_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RA_1LE1RD_0LA1LF_0LD1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LA_1RE1LD_0RA1RF_0RD1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4135_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RB_1RE0LA_1LD0RG_1RG1LF_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=110110 d1a=11 *)
Lemma sbc7_4135_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RC_1LE1RG_0LA1LF_1LE0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4135_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RA_0RD0LA_1LC0LF_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4135_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LA_1RE0LE_1LA1RF_0RG1LG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4135_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_1LE1RG_1RD0LA_---1RD_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4135_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_1LE1RG_1RD0LF_1RB1LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4135_09 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_1RE1RE_1LF0RG_0LD0LA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4135_10 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LE_0RE0LA_1LF0RG_0LC1LB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RE_0LE0RA_1RF0LG_0RC1RB_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4135_11 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LE_1LC0RG_1LF1LA_0LD0LE_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_1LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4135_12 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4135_13 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RF_0LE0LE_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4135_14 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RF_0LE0RC_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.
