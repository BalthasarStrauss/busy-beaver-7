(* SBC7_7732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7732_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_7732_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD1LA_1LE---_1RF0RA_0LE0LC_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD1RA_1RE---_1LF0LA_0RE0RC_0LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7732_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD1RD_1LE0RA_1LF1LE_1RB0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD1LD_1RE0LA_1RF1RE_1LB0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7732_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD1RD_1LE0RA_1LF1LE_1RB0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD1LD_1RE0LA_1RF1RE_1LB0LA_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LB0LE_1RF1LD_1LE1RF_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RB0RE_1LF1RD_1RE1LF_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LE1RD_0LB1LF_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RE1LD_0RB1RF_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1LE1RD_1LB1LF_1LE0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1RE1LD_1RB1RF_1RE0RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_7732_07 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_1RG1RE_0LF0LE_0LB1LD_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_1LG1LE_0RF0RE_0RB1RD_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD0LD_1LE1RD_0LB1LF_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD0RD_1RE1LD_0RB1RF_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=101 d1a=- *)
Lemma sbc7_7732_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LB_---1RE_0LB1RF_1RB0RD_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7732_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LD_1LE1RD_1LB1LF_0RC0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD1RD_1RE1LD_1RB1RF_0LC0RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7732_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LF_1LF1RE_1RC0LC_0LE0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_1LE1RD_1RD1LF_1LB0LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_1RE1LD_1LD1RF_1RB0RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_1LE1RD_1RD1LF_1LB0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_1RE1LD_1LD1RF_1RB0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7732_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_1RE1LF_1LD1RE_1LB0LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_1LE1RF_1RD1LE_1RB0RD_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
