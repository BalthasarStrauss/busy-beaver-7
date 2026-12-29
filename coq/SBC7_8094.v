(* SBC7_8094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8094_00 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RG_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LG_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8094_01 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8094_02 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8094_03 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_04 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---0LG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---0RG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_05 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---0LG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---0RG_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_06 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---0LG_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---0RG_1LE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_07 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---1LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---1RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_08 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---1LG_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---1RG_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_0LA0LF_---1LG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_0RA0RF_---1RG_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LA0LF_---1LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RA0RF_---1RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_11 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LA0LF_---1LG_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RA0RF_---1RG_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_12 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LA0LF_---1LG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RA0RF_---1RG_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_13 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LB0LF_---0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RB0RF_---0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8094_14 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LB0LF_---1LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RB0RF_---1RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
