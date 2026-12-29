(* SBC7_7153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7153_00 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RG0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_7153_01 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0RA_1LE---_1LF0LF_0LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_0LD0LA_1RE---_1RF0RF_0RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7153_02 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0RA_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_0LD0LA_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7153_03 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0RF_1LE0RB_0LA0LD_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7153_04 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0LA_1RE1RE_1LA1RF_0RD0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_7153_05 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_0LA0LE_0LD1LF_1LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_0RA0RE_0RD1RF_1RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7153_06 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_0LA0LE_1RF1LF_1LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_0RA0RE_1LF1RF_1RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7153_07 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_0LA0LE_1RF1LF_1LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_0RA0RE_1LF1RF_1RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110100 d1a=1101 *)
Lemma sbc7_7153_08 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_0LA1LE_0RB0LF_1RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_0RA1RE_0LB0RF_1LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7153_09 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_0LA1LE_0RB0LF_1RE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_0RA1RE_0LB0RF_1LE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7153_10 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7153_11 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7153_12 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7153_13 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LE0LD_0LA0LF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RE0RD_0RA0RF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7153_14 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LE0LD_0LA0LF_1LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RE0RD_0RA0RF_1RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
