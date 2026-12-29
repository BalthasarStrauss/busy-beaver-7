(* SBC7_231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_231_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_231_01 : ~halts (TM_from_str "1RB---_0LC0LG_0RF0LD_0LE1LA_1RC1LB_1LD1RC_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LF0RD_0RE1RA_1LC1RB_1RD1LC_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_231_02 : ~halts (TM_from_str "1RB---_0LC0LG_0RF1RD_0RE1LA_1LF1RC_0LG0RD_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_231_03 : ~halts (TM_from_str "1RB---_0LC0LG_1LD0LD_0RE1LB_0LC1RF_0RG0LD_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD0RD_0LE1RB_0RC1LF_0LG0RD_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_231_04 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_0RE1RB_1LC0RF_1LC1RD_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1RC1LD_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_231_05 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_0RE1RB_1LC0RF_1RD0RB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1LD0LB_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_231_06 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_0RE1RB_1LC0RF_1RD0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1LD0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_231_07 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_0RE1RB_1LC0RF_1RD1LD_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1LD1RD_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_231_08 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1RC_0LA0RE_0RF1RE_1LF1LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1LC_0RA0LE_0LF1LE_1RF1RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_231_09 : ~halts (TM_from_str "1RB---_0LC0LG_1LF0RD_1RE1LG_1RC0RE_0LA0LD_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_231_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_231_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_231_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_231_13 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LB1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_231_14 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LE1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
