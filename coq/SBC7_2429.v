(* SBC7_2429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_00 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE0RE_0LB0RE_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE0LE_0RB0LE_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_01 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_02 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_03 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE0RG_0LB---_1RG0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE0LG_0RB---_1LG0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2429_04 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_05 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE1RC_0LB0RB_1RG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE1LC_0RB0LB_1LG1LF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2429_06 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0RE_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_07 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RA_1RC0LE_1LD0LC_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2429_08 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RA_1RC0LE_1LD0LE_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2429_09 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RA_1RE0LD_1LC0RB_0LG0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2429_10 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RE_1RG0LE_1RG1LA_---0RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2429_11 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA0LE_---1LD_1RG0RC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2429_12 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA0LE_---1LD_1RG0RC_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2429_13 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA1LE_---0RA_1RG0RC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2429_14 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA1LE_0RA0RA_1RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
