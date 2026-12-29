(* SBC7_7462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7462_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_1RE0LA_0RF0LE_1LC1RA_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7462_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_1RE0LA_0RF0LE_1LC1RA_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7462_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_1RE0LA_0RF0LE_1LC1RA_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7462_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RD_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LD_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7462_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RD_0LA1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LD_0RA1RG_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7462_05 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RD_0LA1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LD_0RA1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7462_06 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RG_0LA0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LG_0RA0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7462_07 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RG_0LA0RA_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LG_0RA0LA_0LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7462_08 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LF_1LF1RG_0LA0RA_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LG_0RA0LA_0LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7462_09 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LG_1LF1RD_0LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RG_1RF1LD_0RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7462_10 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE0LG_1LF1RD_0RF1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RG_1RF1LD_0LF1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7462_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LD_0RE1RG_1LF1RD_0LA0RA_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RD_0LE1LG_1RF1LD_0RA0LA_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7462_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF0RF_0LA0RA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF0LF_0RA0LA_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7462_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1LB_0LA0RA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1RB_0RA0LA_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7462_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1LB_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1RB_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
