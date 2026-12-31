(* SBC7_12098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12098_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RA0LD_1LE0LG_1RA0RE_1RA---_0LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12098_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LD_1LE1LF_1RC0RA_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12098_02 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RE0LD_1LE0LG_1RA1RC_1RG---_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12098_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RE1LD_0LC1LD_0RA0RE_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12098_04 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RE1LD_1LC0LD_1RA0RA_---0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12098_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RF0LD_1LE1LF_0LC0LB_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_1LF0RD_1RE1RF_0RC0RB_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12098_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RG0LD_1LE0LG_1RA0RE_1RA---_0LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_12098_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RG0LD_1LE0LG_1RA0RE_1RA---_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12098_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1LE1LG_0RA0RF_1RB0LB_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12098_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_---1RD_0LF0LE_1RA1LD_1RG0RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12098_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1LA1LC_1RA1RC_0RC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12098_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LC0LD_1LE1LG_0RA1RC_1RB---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12098_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE0RE_1LB0RA_1RG0RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12098_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE0RE_1LB0RA_1RG0RD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12098_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LB_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
