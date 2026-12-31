(* SBC7_11062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11062_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_0RD0LE_1LA1LD_1RA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11062_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_0RD0LE_1LA1RG_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11062_02 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_0RF0LE_1LA1LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11062_03 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RD1LC_0LG0RE_0RA1LA_0LD---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11062_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RD1LD_0LG0RE_0RA1LA_0LD---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_11062_05 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD0LB_1RA1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=001010 d1a=001 *)
Lemma sbc7_11062_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD0LE_1RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_11062_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD0LE_1RA1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=001010 d1a=001 *)
Lemma sbc7_11062_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD1LB_1RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_11062_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD1LB_1RA1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11062_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD0LA_0LC0LE_1LB---_0RG0RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD0RA_0RC0RE_1RB---_0LG0LA_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11062_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD1RC_1RE0LC_---0RA_0RE0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11062_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LG1LD_1RE0LD_0LC0RA_0RE1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11062_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0RD_0LE0LE_1LB1LC_1RG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11062_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0RD_0LE0LE_1LB1LC_1RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.
