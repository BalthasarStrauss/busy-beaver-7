(* SBC7_9480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9480_00 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RG1RD_---0RE_1LF0RF_0LA1RB_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LG1LD_---0LE_1RF0LF_0RA1LB_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_1LD1RD_---0RE_1LF1RB_0LA0RB_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_1RD1LD_---0LE_1RF1LB_0RA0LB_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_9480_02 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RE0LD_1LB1RF_0RD0RA_0LF0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_1LE0RD_1RB1LF_0LD0LA_0RF0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA1RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA1LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_0LF0LG_1RE1RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_0RF0RG_1LE1LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_1LF0LG_1RB1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_1RF0RG_1LB1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_1LF0LG_1RD1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_1RF0RG_1LD1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_1LF0LG_1RG0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_1RF0RG_1LG0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_1LF0LG_1RG0RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_1RF0RG_1LG0LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RA_1LF0LG_1RG1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LA_1RF0RG_1LG1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RF_1LF0LG_1RB1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LF_1RF0RG_1LB1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9480_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE0RF_1LF0LG_1RG0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE0LF_1RF0RG_1LG0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE1LE_0LF0LG_1RA0RE_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE1RE_0RF0RG_1LA0LE_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9480_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LE1LE_0LF0LG_1RA0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---0RD_1RE1RE_0RF0RG_1LA0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
