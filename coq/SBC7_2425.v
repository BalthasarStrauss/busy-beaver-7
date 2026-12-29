(* SBC7_2425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2425_00 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_1LA1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2425_01 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_1LC1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2425_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_1RE1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2425_03 : ~halts (TM_from_str "1RB0LC_1RC1LC_0LD1RE_0LA1LD_1RG0RF_0LE0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2425_04 : ~halts (TM_from_str "1RB0LC_1RC1LC_0RD0RE_1LE1RG_0LF0RB_0LA0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2425_05 : ~halts (TM_from_str "1RB0LC_1RC1LC_0RD0RE_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2425_06 : ~halts (TM_from_str "1RB0LC_1RC1LC_0RD0RE_1LE1RG_0LF0RB_1RE0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2425_07 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RE_1LE0LD_1RB1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LE_1RE0RD_1LB1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2425_08 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RE_1LE0LD_1RB1LF_0LA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LE_1RE0RD_1LB1RF_0RA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_2425_09 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RF_0LE0LE_0LG0RF_0RA0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LF_0RE0RE_0RG0LF_0LA0LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2425_10 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RF_1LE0LA_1RE1RF_0RG0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2425_11 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RF_1LE0LD_0LA0LG_1RB0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LF_1RE0RD_0RA0RG_1LB0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2425_12 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RF_1LG0LE_---1LF_0RA0RA_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2425_13 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RG_1LF0LE_---0LC_1RF1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_2425_14 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD1RF_1LE0LD_0LA0RF_0RG1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.
