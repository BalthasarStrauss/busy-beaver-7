(* SBC7_3415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3415_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0RB0RD_0LF1RC_1RG0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_3415_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_1LB1RA_0LD0LB_0RA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD1LF_1RB1LA_0RD0RB_0LA1LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3415_02 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3415_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3415_04 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RB_1RF0LB_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3415_05 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3415_06 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3415_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3415_08 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RG_1RB---_1RE0LF_0LB0RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3415_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_3415_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_0RE0RF_1RF1LE_1RG0LB_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3415_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_1RE0RD_1LF1RG_1RD1LA_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3415_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_1RE0RD_1LF1RG_1RD1LA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_3415_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0LG_1LA0RF_1RF1LE_1RG0LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3415_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RB_0RE0RA_1LD0LF_1LG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
