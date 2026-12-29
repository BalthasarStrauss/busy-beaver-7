(* SBC7_339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_339_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LA0LF_0LD1LG_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_339_01 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LA0LF_0LD1LG_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_339_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RE_0LG0LF_1LE0LA_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RF_1RE1LG_0LF0LB_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=011001 d1a=- *)
Lemma sbc7_339_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RG_1LE1LF_0LG0LB_1RF0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_339_05 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RF_0RE0LF_1LF0RG_0LG1LA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LF_0LE0RF_1RF0LG_0RG1RA_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_06 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1LA_0RE0LF_1LF0RG_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1RA_0LE0RF_1RF0LG_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_07 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1LA_1RE0LF_1LF0RA_0LG0LG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1RA_1LE0RF_1RF0LA_0RG0RG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_08 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1LA_1RE0LF_1LF0RG_0LG0LG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1RA_1LE0RF_1RF0LG_0RG0RG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_09 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1LG_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1RG_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_10 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RB_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_11 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RG_0RE0RB_1LF0LA_1LD0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_339_12 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RG_0RE0RB_1LF0LA_1LD0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_339_13 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LB_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RB_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_339_14 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LB_1LE1RB_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RB_1RE1LB_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
