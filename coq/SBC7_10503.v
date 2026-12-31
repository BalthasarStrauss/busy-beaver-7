(* SBC7_10503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10503_00 : ~halts (TM_from_str "1RB1RA_1LC---_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10503_01 : ~halts (TM_from_str "1RB1RA_1LC---_1RF0LD_0RE0LA_0LC0RF_0RG1LC_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_10503_02 : ~halts (TM_from_str "1RB1RA_1LC0LD_---0RD_1LC1LE_0LF1RG_1RF1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10503_03 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LE0RD_0RF1LC_1RF1LA_1RG---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10503_04 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0LB_0LA0RE_1RF0RG_0RD0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10503_05 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10503_06 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10503_07 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_1LA1LF_1LC1RF_0RG1LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_10503_08 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0RD_1LC1LE_0LF1RG_1RF1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10503_09 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1LE1LB_0LF0LD_1LG0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1RE1RB_0RF0RD_1RG0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10503_10 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LE0LD_1LC0LG_1LF1RG_0RA0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10503_11 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LG0LD_1LE1LC_0RF1RE_0RA0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10503_12 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RG0LD_1RE0LA_0RF0LA_---1RC_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10503_13 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LE0LD_1LB0LG_0RA1RF_0RG---_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10503_14 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LE0RD_0RF0LC_1RF0LA_0LC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
