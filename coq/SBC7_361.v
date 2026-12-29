(* SBC7_361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101001 d1a=101 *)
Lemma sbc7_361_00 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE1LF_0LG0RD_0LB0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_361_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE1LF_0LG1RD_0LB0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_361_02 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RE_1RE1LF_0RF0LG_1LC1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD0LE_1LE1RF_0LF0RG_1RC1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_361_03 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1LA_1RE0LG_1LE0LF_1RB1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1RA_1LE0RG_1RE0RF_1LB1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_361_04 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RC_1LE0RA_0LG1LF_1LG0LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LC_1RE0LA_0RG1RF_1RG0RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_361_05 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_0LE1LF_0RA1LF_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_0RE1RF_0LA1RF_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_361_06 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_0LE1LF_0RA1RC_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_0RE1RF_0LA1LC_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_361_07 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_0LE1RD_0RA1LF_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_0RE1LD_0LA1RF_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_09 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_11 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_12 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_13 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_361_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_1LF0RA_0RB0LE_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
