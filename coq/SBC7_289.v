(* SBC7_289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_289_00 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_0LE0RB_1RC0LF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_289_01 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_0LE0RB_1RC0LF_0RC1LD_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_289_02 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_0LE0RB_1RF0LF_0RC0LB_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_289_03 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_1LE0RF_0RB0RF_0LE0LC_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_289_04 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_1LE0RF_0RB0RF_0RC0LC_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_289_05 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0LD_1LE0RG_1LF0LE_0LG1LB_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD0RD_1RE0LG_1RF0RE_0RG1RB_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_289_06 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE0RG_1RC0LF_0LG0LB_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_289_07 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE0RG_1RC0LF_0LG0LB_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_289_08 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RC_1LE0RB_1LF0LE_1LG1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD0LC_1RE0LB_1RF0RE_1RG1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_289_09 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1RE_0LE0LE_1RG1LF_1LD0LB_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_289_10 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_0LA1LF_1LB0RC_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_0RA1RF_1RB0LC_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_289_11 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_0LA1LF_1LB1RG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_0RA1RF_1RB1LG_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_289_12 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0LA_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0RA_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_289_13 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0LA_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0RA_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_289_14 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0RC_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0LC_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
