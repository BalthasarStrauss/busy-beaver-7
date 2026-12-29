(* SBC7_6551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6551_00 : ~halts (TM_from_str "1RB0RG_0LC1RG_---1RD_1LC1LE_1LG1LF_1RA0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LG_---1LD_1RC1RE_1RG1RF_1LA0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6551_01 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RE1LD_1LC0LD_---0RF_1RF1RA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6551_02 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RF0RD_0LE---_1LB1RC_0RE0LA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6551_03 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RA_1RE0LE_0RF0LC_1LC1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6551_04 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RA_1RE1LC_0RF1LA_1LC1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6551_05 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RE_1LE0LA_0RD1LF_0LE1RA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6551_06 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6551_07 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6551_08 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RF_1RC0LE_1LD1LE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6551_09 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0LG_1LE1RF_0LF1RA_1RC1LE_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_6551_10 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RA_1LE0LA_1LF0RC_0LG0LF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LA_1RE0RA_1RF0LC_0RG0RF_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_6551_11 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RA_1LE0LA_1LF1LF_0LG0LF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LA_1RE0RA_1RF1RF_0RG0RF_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6551_12 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RB_1LE1RA_0LF0RG_0LA0LE_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6551_13 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RB_1LE1RA_0LF0RG_0LA0RG_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6551_14 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RB_1LE1RA_0LF0RG_0LA1LA_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
