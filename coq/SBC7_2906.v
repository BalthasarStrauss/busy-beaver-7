(* SBC7_2906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2906_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_1RD1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_2906_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_1RG1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2906_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_1RG1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2906_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1RE1LD_1RC1LF_---0RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2906_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LA_1LC0LE_0RB0RF_1RG0LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2906_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LA_1LC0LE_0RB0RF_1RG1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2906_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LA_1LC1RC_0RB0RF_1RG0LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2906_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LA_1LC1RC_0RB0RF_1RG1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2906_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_0LC0LC_0RF---_1RG0LA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2906_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_0LC0LC_0RF---_1RG0LG_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_2906_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LC0RA_1LD0RG_0LB---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RC0LA_1RD0LG_0RB---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_2906_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LC0RA_1LD0RG_0LB---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RC0LA_1RD0LG_0RB---_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_2906_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LC0RA_1LD1RG_0LB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RC0LA_1RD1LG_0RB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2906_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LF0RA_0RB1RF_1LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RF0LA_0LB1LF_1RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2906_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1LF0RA_0RB1RF_1LC1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_1RF0LA_0LB1LF_1RC1RG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
