(* SBC7_7464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF1RB_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1LB_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF1RB_0LA1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1LB_0RA1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF1RB_0LA1RG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1LB_0RA1LG_1RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LG_1LF1RB_0LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RG_1RF1LB_0RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LG_1LF1RB_0LA0RE_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RG_1RF1LB_0RA0LE_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_05 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LG_1LF1RB_0RF1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RG_1RF1LB_0LF1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_06 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE1LG_1LF1RB_0LA0LF_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE1RG_1RF1LB_0RA0RF_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_07 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LF_1LF0LF_0LA0RG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RF_1RF0RF_0RA0LG_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_08 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LF_1LF1LC_0LA0RG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RF_1RF1RC_0RA0LG_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_09 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LG_0LF1LC_1LG0RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RG_0RF1RC_1RG0LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_10 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LG_1LF0LG_---0LA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RG_1RF0RG_---0RA_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LG_1LF0LG_1RB0LA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RG_1RF0RG_1LB0RA_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_1RE0LG_1LF1LC_0LF0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_1LE0RG_1RF1RC_0RF0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7464_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF1RB_0LA0RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF1LB_0RA0LA_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7464_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_1RE0LA_0RF0RB_1LC1RA_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
