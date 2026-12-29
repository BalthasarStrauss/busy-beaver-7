(* SBC7_7858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_00 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RE1LD_0LB1RB_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_01 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RE1LD_0LB1RB_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_02 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RE1LD_0LB1RD_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_03 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RE1LD_0LB1RD_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_04 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RE1LD_1LB0LF_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7858_05 : ~halts (TM_from_str "1RB1LD_0LC0LA_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7858_06 : ~halts (TM_from_str "1RB1LD_0LC0LC_0LA1RD_0LE---_1LF0RF_1RG1LB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RC_0RA1LD_0RE---_1RF0LF_1LG1RB_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7858_07 : ~halts (TM_from_str "1RB1LD_0LC0LC_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_08 : ~halts (TM_from_str "1RB1LD_0LC0LC_1RE1LD_1LB0LF_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7858_09 : ~halts (TM_from_str "1RB1LD_0LC0LC_1RE1LD_1LB0LF_1RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7858_10 : ~halts (TM_from_str "1RB1LD_0LC0LC_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7858_11 : ~halts (TM_from_str "1RB1LD_0LC0LD_1LA0LB_1LB1RE_0RF1LE_0RD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RD_1RA0RB_1RB1LE_0LF1RE_0LD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7858_12 : ~halts (TM_from_str "1RB1LD_0LC0LD_1LA0LB_1LB1RE_0RF1LF_0RD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RD_1RA0RB_1RB1LE_0LF1RF_0LD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7858_13 : ~halts (TM_from_str "1RB1LD_0LC0LD_1RE1LD_1LB0LF_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7858_14 : ~halts (TM_from_str "1RB1LD_0LC0LD_1RF0LD_1LE0RC_1LC1LB_1LA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RD_1LF0RD_1RE0LC_1RC1RB_1RA1LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
