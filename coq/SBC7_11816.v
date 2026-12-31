(* SBC7_11816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11816_00 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD1RE_0LA1LD_0RB0RF_1RA0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11816_01 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD1RE_0LA1LD_0RB0RF_1RE0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11816_02 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD1RE_0LA1LD_0RB0RF_1RE0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11816_03 : ~halts (TM_from_str "1RB1RE_1RC0LG_0RD1LF_1LE1RC_0LC---_0LB1LA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_0LD1RF_1RE1LC_0RC---_0RB1RA_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_11816_04 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RE_---0LE_0RF1LF_1LA0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11816_05 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11816_06 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11816_07 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11816_08 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD---_0LE0RF_1RG1LD_0RG0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11816_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD0LG_1LF0RE_1RD0RC_---1LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11816_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RD_1RA0LA_1LF---_0RG0LG_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11816_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RD_1RA0LA_1LF0RG_0RE0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11816_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RG_1RA0LA_1LF0LD_0RE0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11816_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0LF_0LE---_1LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11816_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RF_1LC0LE_1LA1LF_1RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
