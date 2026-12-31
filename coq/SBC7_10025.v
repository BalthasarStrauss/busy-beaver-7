(* SBC7_10025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10025_00 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD1LC_0LE0LB_1LF1RG_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD1RC_0RE0RB_1RF1LG_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10025_01 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10025_02 : ~halts (TM_from_str "1RB1LF_1LC1LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10025_03 : ~halts (TM_from_str "1RB1LF_1LC1LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10025_04 : ~halts (TM_from_str "1RB1LF_1LC1LC_1RD1RC_0LE1RG_---1RF_0LA1LG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10025_05 : ~halts (TM_from_str "1RB1LF_1LC1LC_1RE0LD_0RC1LA_1LD1RD_0LC0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RC_1LE0RD_0LC1RA_1RD1LD_0RC0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10025_06 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RA1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LA1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10025_07 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_08 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10025_09 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_10 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_11 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_12 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_13 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD1LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD1RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10025_14 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD1LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD1RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
