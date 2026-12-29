(* SBC7_2311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2311_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1RD1LA_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1LD1RA_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2311_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_0RB0RB_0RE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_0LB0LB_0LE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2311_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_0RB0RB_0RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_0LB0LB_0LE0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2311_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_1LF0RB_0RE0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_1RF0LB_0LE0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2311_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_1LF0RB_0RE1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_1RF0LB_0LE1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2311_05 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_1LF0RB_0RE1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_1RF0LB_0LE1RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_2311_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0LC_0RE1LA_1RF---_0RG1RA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0LD_1RE0LA_0RB---_1LB0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0LD_1RE0LA_0RB0RE_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0LD_1RE0LA_0RB1RD_0RG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0RA_1RE0LE_0RB0LA_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0RA_1RE0LE_0RB0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0RD_1RF1LE_0LF1LF_0RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD0LD_1LF1RE_0RF1RF_0LB1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2311_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
