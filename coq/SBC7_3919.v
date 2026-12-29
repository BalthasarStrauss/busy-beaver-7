(* SBC7_3919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RF_1LA1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LF_1RA1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3919_01 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RF_1LB1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LF_1RB1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_02 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RF_1RB1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LF_1LB1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3919_03 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1LA1LC_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1RA1RC_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_04 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1LA1LC_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1RA1RC_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3919_05 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1LB1LC_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1RB1RC_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_06 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1LB1LC_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1RB1RC_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3919_07 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1RB1LC_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1RB1LC_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1RB1LC_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_10 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1RB1LC_0RB0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3919_11 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_0LE1RG_1RB1LC_0RB0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3919_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD---_1RE0LE_1LA0RB_1RC1LG_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3919_13 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD---_1RE1LA_1RF0RE_1LD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3919_14 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LA_0RE0LC_1LA0LG_1RC1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RA_0LE0RC_1RA0RG_1LC1RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
