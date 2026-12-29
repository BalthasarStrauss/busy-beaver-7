(* SBC7_1196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1196_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1RG_1RF0RA_1LD0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1LG_1LF0LA_1RD0LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1196_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1RG_1RF0RE_1LD0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1LG_1LF0LE_1RD0LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1196_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1RG_1RF1LC_1LD0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1LG_1LF1RC_1RD0LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1196_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF1RD_1LE0RC_1RF0LB_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1196_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC0LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC0RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC0RE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC0LE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC0RE_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC0LE_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1196_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LC1LG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RC1RG_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1196_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RA_1LG0RE_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LA_1RG0LE_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RC_1LC0RE_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LC_1RC0LE_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1196_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RE_1LC0LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LE_1RC0RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RE_1LC0RE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LE_1RC0LE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1196_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RE_1LC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LE_1RC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
