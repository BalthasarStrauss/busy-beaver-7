(* SBC7_2350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2350_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LB0RA_0RC1LE_0LF0LC_1LB0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_2350_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LB0RA_1RE1LE_0LF0RG_1LB0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2350_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LB0RG_1RG1LE_0LF---_0LA1LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LD_1RB0LG_1LG1RE_0RF---_0RA1RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2350_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0LE_0RG1LE_1RG0LF_1LE1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2350_04 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_0RC0LE_---0LF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2350_05 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RA_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2350_06 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_0LF1LE_0RA1LE_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2350_07 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RG_0LG1LE_0RA1LF_0RA---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2350_08 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2350_09 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD0LF_1RE1LG_1LA0LG_1RE0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2350_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD0RG_0LE---_1LF1LE_0LA0LA_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LD_1LD0LG_0RE---_1RF1RE_0RA0RA_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2350_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD1LF_1RE1LG_1LA0LG_0LC1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_2350_12 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD1LF_1RE1RB_1RF---_1RG0LA_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2350_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD---_1LE1RD_1RB1LF_0LG0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD---_1RE1LD_1LB1RF_0RG0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2350_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD---_1LE1RD_1RB1LF_0LG0LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD---_1RE1LD_1LB1RF_0RG0RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
