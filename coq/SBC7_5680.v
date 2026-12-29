(* SBC7_5680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_5680_00 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0RG_1LE---_0LF0LC_0RE0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5680_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1LE_1RE0LF_1LD0LG_1LE---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1RE_1LE0RF_1RD0RG_1RE---_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5680_02 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA---_0RF0LE_1RF1LC_0LG1LA_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA---_0LF0RE_1LF1RC_0RG1RA_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5680_03 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA---_0RG0LE_1LF1LC_1LD1LF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA---_0LG0RE_1RF1RC_1RD1RF_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5680_04 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA---_0RG0LE_1LF1LC_1LD1LF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA---_0LG0RE_1RF1RC_1RD1RF_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5680_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA---_0RG0LE_1LF1LC_1LD1LF_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA---_0LG0RE_1RF1RC_1RD1RF_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5680_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RA_0LE1LD_0LC0LF_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0LA_0RE1RD_0RC0RF_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=001101 d1a=- *)
Lemma sbc7_5680_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RC_1LE0LE_0LE1LF_0LC1LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=001101 d1a=- *)
Lemma sbc7_5680_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RC_1LE0RE_0LE1LF_0LC1LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5680_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_1LE1RB_1LF1LA_1LG0LE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB---_1RE1LB_1RF1RA_1RG0RE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5680_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_1LE1RB_1LF1LA_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB---_1RE1LB_1RF1RA_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5680_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_1LE1RB_1LF1LA_1LG0LE_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB---_1RE1LB_1RF1RA_1RG0RE_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5680_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_1LE1RB_1LF1LA_1LG0LE_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB---_1RE1LB_1RF1RA_1RG0RE_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5680_13 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB1LE_1RE0LF_1LD0LG_1LE---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB1RE_1LE0RF_1RD0RG_1RE---_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_5680_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD---_0RG0LE_0LF1LF_1LG0RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD---_0LG0RE_0RF1RF_1RG0LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
