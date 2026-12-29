(* SBC7_7625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7625_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RF_0LA1LB_---1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LF_0RA1RB_---1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_01 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RF_0LA1RB_---1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LF_0RA1LB_---1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7625_02 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RG_0LA1RF_1LB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LG_0RA1LF_1RB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7625_03 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RG_0LF1RB_0RD0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LG_0RF1LB_0LD0RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7625_04 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RG_0LF1RB_1RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LG_0RF1LB_1LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_05 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE0RB_1LF0RD_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE0LB_1RF0LD_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_06 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE0RB_1LF1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE0LB_1RF1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_07 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE0RB_1RD1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE0LB_1LD1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_08 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE1RB_1LF1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE1LB_1RF1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_09 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE1RB_1RD1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE1LB_1LD1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7625_10 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RF_0LE1RE_1RD1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LF_0RE1LE_1LD1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7625_11 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LE_0LA0LD_0RF---_1LB1RB_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RE_0RA0RD_0LF---_1RB1LB_0RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7625_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LE_0LA0LD_0RF---_1LB1RB_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RE_0RA0RD_0LF---_1RB1LB_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7625_13 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LE_0LA0LD_0RF---_1LB1RB_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RE_0RA0RD_0LF---_1RB1LB_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7625_14 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LE_0LA0LD_0RF---_1LB1RB_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RE_0RA0RD_0LF---_1RB1LB_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
