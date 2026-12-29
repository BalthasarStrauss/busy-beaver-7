(* SBC7_268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_268_00 : ~halts (TM_from_str "1RB---_0LB0LC_0RD0RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_268_01 : ~halts (TM_from_str "1RB---_0LB0LC_0RD0RE_0LE0LD_1RF1LG_0RG1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0LD0LE_0RE0RD_1LF1RG_0LG1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_268_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LG_0LE0RD_0RC1RF_1LC0LA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RG_0RE0LD_0LC1LF_1RC0RA_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_268_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RC_0RE1RB_1LF1LA_0LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LC_0LE1LB_1RF1RA_0RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_268_04 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_1LE0RF_1RG0LF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_268_05 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_0RE0LA_1LF0RF_0LC0RF_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RG_0LE0RA_1RF0LF_0RC0LF_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_268_06 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_0RE0LA_1LF0RF_0LC1RD_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RG_0LE0RA_1RF0LF_0RC1LD_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_268_07 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_1RE1RA_1RF1RE_1LB0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_268_08 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_1RE1RA_1RF1RE_1LG0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_268_09 : ~halts (TM_from_str "1RB---_0LB0RC_0RD0LE_1LE0RE_0LF1RC_1RC1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_268_10 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_268_11 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_268_12 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LF_0LE0RF_0LA1LE_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RF_0RE0LF_0RA1RE_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_268_13 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LE_0RE0RG_1LF0LA_0LC0LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RE_0LE0LG_1RF0RA_0RC0RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_268_14 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RE_1LE0RC_1RB0LF_1LG1LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1LE_1RE0LC_1LB0RF_1RG1RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
