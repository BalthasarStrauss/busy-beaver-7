(* SBC7_356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_---0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_---0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_---0RE_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_---0LE_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LD0RA_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RD0LA_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LE0RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RE0LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0RG0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0LG0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0RG0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0LG0LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_1RB0RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_1LB0LF_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0RE---_0LB1LF_0LG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0LE---_0RB1RF_0RG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_356_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_1RE0RB_1LB0RD_1LG1LC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_1LE0LB_1RB0LD_1RG1RC_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_09 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LE_0LE0RB_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RE_0RE0LB_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LE_0LE0RG_1RB1LC_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RE_0RE0LG_1LB1RC_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LF_0LE0RG_1RB1LC_1RB0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RF_0RE0LG_1LB1RC_1LB0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_356_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LG_0RE---_0LB1LF_0LG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RG_0LE---_0RB1RF_0RG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_356_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RA_1RE0RB_1LB0RD_1LG1LC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LA_1LE0LB_1RB0LD_1RG1RC_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_356_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LE0LD_1LA1LF_1LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_0RE0RD_1RA1RF_1RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
