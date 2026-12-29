(* SBC7_223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_223_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LE_0RE0RB_1LF0LA_0LC1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RE_0LE0LB_1RF0RA_0RC1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_223_01 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LE_0RE0RG_1LF0LA_0LC0LF_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RE_0LE0LG_1RF0RA_0RC0RF_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_223_02 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF0RF_0LC0LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF0LF_0RC0RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_223_03 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF0RF_0LC0LA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF0LF_0RC0RA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_223_04 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_223_05 : ~halts (TM_from_str "1RB---_0LB1LC_0RD0LE_1LE1RC_0LF0RA_1RC1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_223_06 : ~halts (TM_from_str "1RB---_0LB1LC_0RD0RE_1LF1LA_0LA1RC_0LG0LF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0LD0LE_1RF1RA_0RA1LC_0RG0RF_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_223_07 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0RD_1LF1RE_0RD1RB_0LG0LF_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RA0LD_1RF1LE_0LD1LB_0RG0RF_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_223_08 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LE_1RE1LG_0RG0RF_1RE1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD0RE_1LE1RG_0LG0LF_1LE1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_223_09 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LE_1RE1LG_0RG0RF_1RE1LF_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD0RE_1LE1RG_0LG0LF_1LE1RF_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_223_10 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1LE_0LE0RE_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_223_11 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1LE_1RE0LG_1LC0RF_1RE1RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1RE_1LE0RG_1RC0LF_1LE1LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_223_12 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1LE_1RE0LG_1LC0RF_1RE1RD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1RE_1LE0RG_1RC0LF_1LE1LD_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_223_13 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1RE0RD_1RF0RC_0RB0RB_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_223_14 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
