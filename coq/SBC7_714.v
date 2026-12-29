(* SBC7_714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_714_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LA_0RF0LA_0RG0LE_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RA_0LF0RA_0LG0RE_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_714_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LA_0RF0LA_1LE0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RA_0LF0RA_1RE0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_714_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LA_1RC0LA_0RG0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RA_1LC0RA_0LG0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_714_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LA_1RC1RB_1LG0RE_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RA_1LC1LB_1RG0LE_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_714_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0RE0RA_1RB0LB_1RG1RF_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_714_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LC0LD_1RB1LF_1RD0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RC0RD_1LB1RF_1LD0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_714_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LE0LC_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RE0RC_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_714_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LE0RA_1RB1LG_1RG1RB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RE0LA_1LB1RG_1LG1LB_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_714_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1RD_1LD0LC_1RB0LF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1LD_1RD0RC_1LB0RF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_714_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1RD_1LE0LD_1RB0LB_1RG0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1LD_1RE0RD_1LB0RB_1LG0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_714_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE0LD_1LB1LG_1RB0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF0RD_1RE0RD_1RB1RG_1LB0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_714_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE1RE_0LB0LG_1RB0RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF0RD_1RE1LE_0RB0RG_1LB0LA_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_714_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE1RG_0LB0LG_1RB0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF0RD_1RE1LG_0RB0RG_1LB0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_714_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_1RE0RE_0LF0LB_1RE1RA_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_714_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_1LE0LD_1RF0LD_1RG0RA_1RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
