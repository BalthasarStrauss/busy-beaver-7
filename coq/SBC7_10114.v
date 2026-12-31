(* SBC7_10114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10114_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1RC_0LA---_0LC1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1LC_0RA---_0RC1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10114_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RB_1LE1RA_1RA---_0LB0LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10114_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RG_1LA0RF_0RF0LA_0LD0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10114_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RG_1LA0RF_0RF1RC_0LD1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10114_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RG_1LE0RB_0LA0LD_0RE0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10114_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RG_1LE0RB_0LA0LD_1RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_10114_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA---_1RF0LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10114_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA---_1RF0LG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10114_08 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA0LG_1RF1LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10114_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_10114_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_0RA0LE_1LD0RC_1LG---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10114_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_0RA0LE_1LD0RC_1LG---_0RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10114_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_0RA0LE_1LD0RC_1LG---_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10114_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_0RF0LE_1LD0RC_1RB1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10114_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_0LD0RC_0LG1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
