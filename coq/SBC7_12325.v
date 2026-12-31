(* SBC7_12325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12325_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=000 d1a=1 *)
Lemma sbc7_12325_01 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RG_1LE0RA_1LC1LA_---1RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;0;0] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12325_02 : ~halts (TM_from_str "1RB1RG_0RC1RG_0RD0LE_1RE0RC_0LF1RB_0LA1RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12325_03 : ~halts (TM_from_str "1RB1RG_0RC1RG_0RD0LE_1RE0RC_0LF1RB_0LA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12325_04 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LB0LD_1LE---_1RF1LC_1RG0RA_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12325_05 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD---_0LE1RA_1LA1LF_1RD0LE_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12325_06 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD---_1RE1RE_0RA0LF_0LG1LA_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12325_07 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LA_0LE0RB_1LC1LF_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12325_08 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD1RA_1LE---_1RC0LF_1LA1LE_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12325_09 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1RE_0LE0LE_1RF1RB_0RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12325_10 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1RE_0LE0RC_1RF1RB_0RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12325_11 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1RE_1RC0LE_1RF1RB_0RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110010 d1a=11001 *)
Lemma sbc7_12325_12 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1RE_1RC0LE_1RF1RB_0RG0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12325_13 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RA1LD_1LE---_1LF0RG_1LC0LC_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12325_14 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RA1LD_1LE---_1LF0RG_1LC1LB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
