(* SBC7_4122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_4122_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0RB0LE_---1LA_1RD0LB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_4122_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0RB0LE_---1LA_1RD0LB_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_4122_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0RB0LE_---1LA_1RD0LB_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4122_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_0RE1LC_1RA1RA_0LD0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4122_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1LD_0LB0RC_1RF0RE_1LC1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4122_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RF0LD_0LE1LA_1RF0LA_0RA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4122_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RF0LD_0LE1RG_1RF0LA_0RA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4122_07 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0LD_0LA1RE_1LA0RG_1LC1LG_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD0RD_0RA1LE_1RA0LG_1RC1RG_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4122_08 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RC_1RE1LC_0RF0RB_1LG0RG_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_4122_09 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RG_1LE0RE_1RF0LC_1LE0RA_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4122_10 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LD_1LA0RE_1RD0RA_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RD_1RA0LE_1LD0LA_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4122_11 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LD_1LA0RE_1RD0RA_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RD_1RA0LE_1LD0LA_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4122_12 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LE_0RE1LD_1RF0LA_1LG0RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RE_0LE1RD_1LF0RA_1RG0LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4122_13 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LE_1LA0RE_1RD0RF_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RE_1RA0LE_1LD0LF_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4122_14 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1LF_1RF1LE_1LG0RC_0RE0LG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1RF_1LF1RE_1RG0LC_0LE0RG_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
