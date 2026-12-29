(* SBC7_2814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2814_00 : ~halts (TM_from_str "1RB0LD_1RC---_0LD0RG_1LE0RE_1RF0LC_1LE0RA_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2814_01 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LD_1LE0LD_0RF0LC_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2814_02 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LD_1LF1LE_0RA0RF_0RG0LC_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2814_03 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LD_1RE1LA_1LF1RG_0RC1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2814_04 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LE_1RB1LA_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2814_05 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1RA_1RE1LC_0RF0LG_1RA1RD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2814_06 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1RA_1RE1LC_0RF1LG_1RA1RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2814_07 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1RA_1RE1LC_0RF1LG_1RA1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2814_08 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1RE_0LA1LD_0RG0RF_1LB0RC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2814_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1RG_1RE1LA_1LF1RG_1RC1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2814_10 : ~halts (TM_from_str "1RB0LD_1RC---_0RD---_1LE1RF_0LF0RA_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2814_11 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0LE_1LE0LC_1LF1LA_1RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0LD0RE_1RE0RC_1RF1RA_1LG0LF_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=1 *)
Lemma sbc7_2814_12 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RB_1LE1RA_0LF0RA_0LA0LG_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_2814_13 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RB_1LE1RA_0LF0RA_0LA0LG_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_2814_14 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RE_1LE1LF_0LA1RG_1RE0LA_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.
