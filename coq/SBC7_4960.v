(* SBC7_4960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF0RD_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF0LD_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF0RD_0LG---_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF0LD_0RG---_1LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_02 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF1LF_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF1RF_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_04 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF1LF_0LG---_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF1RF_0RG---_1LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_05 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1RD1LF_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1LD1RF_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_06 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1RD1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1LD1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_07 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1RD1LF_0LG---_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1LD1RF_0RG---_1LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4960_08 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE1LG_1RB1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4960_09 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RE_0LE0RF_1RB1RC_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4960_10 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_1LE1RB_1LA0LE_0RG---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4960_11 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_1LE1RB_1LA0LE_0RG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4960_12 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_1LE1RB_1LA0LE_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4960_13 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RG_0RE1LF_1LF1RC_0LB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4960_14 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RG_1LE0RF_1LA0LE_0LA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
