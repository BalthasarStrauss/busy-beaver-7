(* SBC7_2824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_2824_00 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LD1RF_1LE1RD_---0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2824_01 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0LE_1LE1RF_0LB1LC_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2824_02 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0LE_1LE1RF_0LB1RF_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_2824_03 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0RA_0LE1LB_1LF0RE_0LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_0LD0LA_0RE1RB_1RF0LE_0RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2824_04 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RF_1LC0LE_1LA0LF_0RA0LG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_2824_05 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RF_1LC0LE_1LA0LF_0RA1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2824_06 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RG_0LE0LF_1LA0RG_0RD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2824_07 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RG_0LE0LF_1LA0RG_1LA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_2824_08 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RG_1LE0LF_0RD0LB_1LA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2824_09 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD1RE_0LA1LD_1RG0RF_---0RC_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2824_10 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD1RE_0LA1LD_1RG0RF_---0RC_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2824_11 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD0RA_1RE0LF_1LE1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2824_12 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA---_0LE1LD_1RE1RF_1RB0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2824_13 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1LG_1LC1RE_0RF---_0RB0RF_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2824_14 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LB0RD_1LG0RE_1RF---_1LA0RF_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_0RB0LD_1RG0LE_1LF---_1RA0LF_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
