(* SBC7_3030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE1RF_0LB0RA_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE1RF_0LB0RA_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE1RF_0LB0RA_0RG0RE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE1RF_0LB0RA_0RG1RG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD0LF_1LE1RB_0LB0RA_0RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3030_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1LF_1LE1RG_0LB0RC_0RA---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3030_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1RA_0RE0RF_1LF0RB_1LG---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3030_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1RE_0LE1LA_1LB1RF_1RG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3030_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0LF_1LE0RE_0LC1RF_---1RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3030_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RA_0LC0LE_1LF---_0LA0LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LA_0RC0RE_1RF---_0RA0RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3030_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RA_0LC0LE_1LF---_0LA0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LA_0RC0RE_1RF---_0RA0RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3030_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_1RF0LE_1LA1LD_1RC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=001001 d1a=1001 *)
Lemma sbc7_3030_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RE_1LC0LE_1LF0RG_1LG---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;0;0] [0;0;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3030_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RE_1RE0LE_0RF0LA_0LB1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3030_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RE_1RE0LE_0RF0LE_0LB1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
