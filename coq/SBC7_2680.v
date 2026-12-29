(* SBC7_2680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2680_00 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RF_0LE1RG_1LB1LC_0LA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LF_0RE1LG_1RB1RC_0RA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2680_01 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RF_0LE1RG_1LB1LC_0LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LF_0RE1LG_1RB1RC_0RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2680_02 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE0LE_1LF1LA_0LA0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE0RE_1RF1RA_0RA0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2680_03 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE0LE_1LF1LA_0LA0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE0RE_1RF1RA_0RA0LC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2680_04 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1LF_1LE0LE_1RA1LC_0LG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1RF_1RE0RE_1LA1RC_0RG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2680_05 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1LF_1LE0LE_1RA1LC_1LG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1RF_1RE0RE_1LA1RC_1RG0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE1LF_---1RC_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_07 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE1LF_---1RC_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_08 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_---1LF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_---1LF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_10 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_0RG1LF_0LE0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_0RG1LF_0LE0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_12 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_1RG1LF_0LE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_13 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_---1LF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2680_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_---1LF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
