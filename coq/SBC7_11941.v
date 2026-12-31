(* SBC7_11941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11941_00 : ~halts (TM_from_str "1RB1RF_0RC0LB_0RD0RB_1RE1RA_0LA1LF_0LE0LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_11941_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RA_1LE---_0LF0LD_0RG1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0LA_1RE---_0RF0RD_0LG1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11941_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11941_03 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11941_04 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11941_05 : ~halts (TM_from_str "1RB1RF_0RC0LB_1RD0RG_1LE1LA_1RC0LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_11941_06 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0RA_0LE1LG_1RB1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD0LA_0RE1RG_1LB1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11941_07 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0RA_1LE---_0LG0RF_0RE0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD0LA_1RE---_0RG0LF_0LE0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11941_08 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RE_0LE---_0RG1RF_0LF1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11941_09 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RG_0RD1LE_0LA0RB_0LD---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11941_10 : ~halts (TM_from_str "1RB1RF_0RC0LC_1RD1LC_1RE1LB_0LB1RF_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11941_11 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD---_1LE1RG_1RG1LF_0LB0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11941_12 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD1RA_1LE1LD_1RC1RB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11941_13 : ~halts (TM_from_str "1RB1RF_0RC0LD_0RD0RB_1RE1RA_0LA1LF_0LE1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11941_14 : ~halts (TM_from_str "1RB1RF_0RC0LD_0RD0RB_1RE1RG_0LA1LF_0LE1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
