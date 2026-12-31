(* SBC7_11030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_11030_00 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD0RE_1LE0RA_1LF---_0LG1RB_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_11030_01 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_0LE1RF_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11030_02 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1LF_0LA0RE_0RC0LC_0RB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_03 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RA_0LA0RE_0RB0LF_1LD0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_04 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RF_0LA0RE_0RC0LC_0LB1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_05 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RF_0LA0RE_0RC0LC_0RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_06 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RF_0LA0RE_0RC0LC_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_07 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RF_0LA0RE_0RC0LC_0RD1LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11030_08 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RF_0LA0RE_0RC0LC_1LB1RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11030_09 : ~halts (TM_from_str "1RB1RC_1LA---_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11030_10 : ~halts (TM_from_str "1RB1RC_1LA---_0LD1LD_1RE0LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11030_11 : ~halts (TM_from_str "1RB1RC_1LA---_0LF0LD_1RE1LD_0RA1LC_0RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11030_12 : ~halts (TM_from_str "1RB1RC_1LA---_0LF0RD_1RE1LC_0RC0RG_1LD0LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11030_13 : ~halts (TM_from_str "1RB1RC_1LA---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11030_14 : ~halts (TM_from_str "1RB1RC_1LA---_0RF0LD_1LC0LE_1RC1LG_0RG0LA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LF0RD_1RC0RE_1LC1RG_0LG0RA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
