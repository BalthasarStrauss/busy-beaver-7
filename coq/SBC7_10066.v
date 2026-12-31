(* SBC7_10066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10066_00 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10066_01 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1LE1RG_0RA---_0LB0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10066_02 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1LE1RG_0RA0RC_0LB0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10066_03 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_0LG0RE_---0RF_1LD1RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RC_1RD0LA_0RG0LE_---0LF_1RD1LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_10066_04 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD1RG_1RF0LE_---0LD_0LA0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10066_05 : ~halts (TM_from_str "1RB1LF_1RC0LC_1RD1LC_1LE1RG_1RD0LA_---0RB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_10066_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LB0RE_1LA1LB_1RF1RE_1RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10066_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LA_1RE1RG_1LA0RB_0LE0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RA_1LE1LG_1RA0LB_0RE0LF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10066_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LC_0LE0LB_1LA---_1LC0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RC_0RE0RB_1RA---_1RC0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_10066_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LG_1LE1RF_0LA0LC_0RB0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_10066_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RB_1LE0RA_0LF---_1RG0LA_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10066_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RG_1LE0RB_0LA0LD_0RB1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10066_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RG_1LE0RB_0LA0LD_0RE0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10066_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RG_1LE0RB_0LA0LD_0RE1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10066_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RG_1LE0RE_0LA0LF_1LE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
