(* SBC7_4357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4357_00 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RD_0RE0LF_1RC1LE_1LA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0LD_0LE0RF_1LC1RE_1RA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4357_01 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_0RG1LA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4357_02 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_0RG1LE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4357_03 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_0RG1RB_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4357_04 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_1LB1LA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4357_05 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_1LB1LE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4357_06 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_0LE---_1RA0LF_1LB1RB_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4357_07 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1LF_0LE0RA_1RB1LC_1RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1RF_0RE0LA_1LB1RC_1LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4357_08 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1LF_0LE0RA_1RB1LC_1RB---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1RF_0RE0LA_1LB1RC_1LB---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4357_09 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1LF_0LE0RA_1RB1LC_1RB---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1RF_0RE0LA_1LB1RC_1LB---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4357_10 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1LF_0LE0RA_1RB1LC_1RB---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1RF_0RE0LA_1LB1RC_1LB---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4357_11 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4357_12 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4357_13 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0LF_1LE0LG_0LA1LF_0LE---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD0RF_1RE0RG_0RA1RF_0RE---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4357_14 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD0LF_1LE0LG_0LA1LF_0LE---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD0RF_1RE0RG_0RA1RF_0RE---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.
