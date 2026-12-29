(* SBC7_3542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_1LE1LF_0RD0LG_1RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA0RD_1RE1RF_0LD0RG_1LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE0RA_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE0LA_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE0RA_0RF0LG_0RC1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE0LA_0LF0RG_0LC1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE0RC_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE0LC_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE0RC_0RF0LG_0RC1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE0LC_0LF0RG_0LC1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE0RF_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE0LF_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE1LB_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE1RB_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE1LB_0RF0LG_0RC1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE1RB_0LF0RG_0LC1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3542_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB0LD_1LE1LF_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB0RD_1RE1RF_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3542_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0LB1LE_1RF0LG_1RA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0RB1RE_1LF0RG_1LA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3542_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0LB1LE_1RF1LG_1RA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0RB1RE_1LF1RG_1LA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3542_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0LB1LE_1RF1LG_1RA0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0RB1RE_1LF1RG_1LA0RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3542_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0LB1LE_1RF1LG_1RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0RB1RE_1LF1RG_1LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3542_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0RE---_1LF1RE_0LB1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0LE---_1RF1LE_0RB1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_3542_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1RD1LE_1RF0LB_0RG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_1LD1RE_1LF0RB_0LG0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.
