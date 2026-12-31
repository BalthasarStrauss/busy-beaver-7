(* SBC7_10706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10706_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RB_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10706_01 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0LB0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10706_02 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RG_0RC0RB_0LB0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10706_03 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1RG_0RC0RC_0LB0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10706_04 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1RE_1LE1RF_0LB---_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10706_05 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10706_06 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10706_07 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_08 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_09 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_10 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_11 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_12 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_13 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA1RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10706_14 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1RE1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1LE1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
