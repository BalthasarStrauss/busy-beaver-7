(* SBC7_4375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4375_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_0LD0RE_1RE1LA_0RF---_1LC0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0RD0LE_1LE1RA_0LF---_1RC0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4375_01 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD---_1LE0RE_0LF0RC_1RC1LA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD---_1RE0LE_0RF0LC_1LC1RA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4375_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0LF_1RE0LA_1LC0RC_1LA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0RF_1LE0RA_1RC0LC_1RA---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4375_03 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0LF_1RE1LD_1LC0RC_1LA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0RF_1LE1RD_1RC0LC_1RA---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4375_04 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD1RF_1LE1LD_1LF---_1LB0RC_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD1LF_1RE1RD_1RF---_1RB0LC_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4375_05 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0LF_0LE1RA_1RF1LC_0RA---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0RF_0RE1LA_1LF1RC_0LA---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4375_06 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0LF_0LE1RC_1LB1LC_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0RF_0RE1LC_1RB1RC_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_07 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RA_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LA_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_08 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RA_0RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LA_0LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RA_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LA_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RF_0RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LF_0LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_11 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RF_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LF_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_12 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RG_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LG_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RG_0RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LG_0LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4375_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE0RG_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE0LG_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
