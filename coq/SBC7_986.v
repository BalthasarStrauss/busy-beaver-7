(* SBC7_986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_986_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1LE1LD_1RB0LG_0RA1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1RE1RD_1LB0RG_0LA1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_986_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RE1LE_1LG1RB_1RB0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LE1RE_1RG1LB_1LB0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_986_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1LA1LE_1LC1LC_0RC1LB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1RA1RE_1RC1RC_0LC1RB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_986_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1RB0LE_0LG0RA_1RG0RA_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1LB0RE_0RG0LA_1LG0LA_1RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_986_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1RB0LE_0LG0RD_1RG0RA_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1LB0RE_0RG0LD_1LG0LA_1RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_986_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1RC1LE_1LG1RB_0RG0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1LC1RE_1RG1LB_0LG0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_986_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1RC1LE_1LG1RB_1RB0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1LC1RE_1RG1LB_1LB0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_986_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1RC1LE_1LG1RB_1RD0RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1LC1RE_1RG1LB_1LD0LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_986_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LC0RE_1RB0LF_1LG1RD_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RC0LE_1LB0RF_1RG1LD_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_986_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1LE0LD_1RB0LC_1RG0RA_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_1RE0RD_1LB0RC_1LG0LA_1LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_986_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1LE0LD_1RB0LC_1RG0RE_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_1RE0RD_1LB0RC_1LG0LE_1LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_986_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1RE0LD_0LF1RG_0RC0RG_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_986_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1RE0LD_0LF1RG_0RC1LD_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_986_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1RE0LD_1LB1RG_0RC0LC_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_986_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1RF0LE_1LD0LE_0RC1RG_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
