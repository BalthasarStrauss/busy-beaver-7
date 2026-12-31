(* SBC7_10505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_10505_00 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RF0LD_1LE0RC_0LC1LB_0RA0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_1LF0RD_1RE0LC_0RC1RB_0LA0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_10505_01 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RF0LD_1LE0RC_0LC1LB_0RD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_1LF0RD_1RE0LC_0RC1RB_0LD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA0RE_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA0LE_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA1LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA1RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA1LD_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA1RD_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA1RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA1LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RE1RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LE1LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RF1RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LF1LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10505_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LD_1RA0LF_0LC1LG_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RD_1LA0RF_0RC1RG_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10505_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0RB1LE_1LF1LG_0LA0LD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0LB1RE_1RF1RG_0RA0RD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10505_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0RB1LE_1LF1LG_0LA0LD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0LB1RE_1RF1RG_0RA0RD_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10505_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_0RA1LB_1LG0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_0LA1RB_1RG0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10505_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_0RD0LD_1RB0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_0LD0RD_1LB0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10505_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_0RD0LD_1RB0LG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_0LD0RD_1LB0RG_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10505_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_1RB0LD_0RB0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_1LB0RD_0LB0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
