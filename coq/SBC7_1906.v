(* SBC7_1906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_1906_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RE_1RE1LF_0LD1RA_---1LG_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_1906_01 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RE_1RE1LF_0LD1RA_---1LG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1906_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RG_1LE0RE_1RA0LF_0LA0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1906_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RG_1LE0RE_1RA0LF_0LA0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_1906_04 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RG_1LE1LE_---1LF_0LA0LD_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1906_05 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1RG_1LE1LE_---1LF_0LA1LG_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1906_06 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG0LC_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1906_07 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG1RE_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1906_08 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG1RG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1906_09 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD1LF_1RE---_1LF1RA_0LG0LF_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1906_10 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD0RE_1LA0LE_0RF1LG_0LD0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD0LE_1RA0RE_0LF1RG_0RD0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1906_11 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD0RE_1LA0LE_0RF1LG_0LD1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD0LE_1RA0RE_0LF1RG_0RD1RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_1906_12 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD0RF_1LE---_0LA0LD_1RG0RA_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1RD0LF_1RE---_0RA0RD_1LG0LA_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1906_13 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_0LE0RA_0RF1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1906_14 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_0LE0RA_0RG0RF_0LC---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
