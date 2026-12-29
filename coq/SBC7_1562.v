(* SBC7_1562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RG_0RE---_1LF1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1562_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RG_0RE0RB_1LC1LF_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1562_05 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0RA_1LE1LA_0LA1LF_1LA---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_0RD0LA_1RE1RA_0RA1RF_1RA---_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_06 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD1RF_1RE---_1LE0LA_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1562_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD1RF_1RE0LA_1LD---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1562_09 : ~halts (TM_from_str "1RB0LB_0RC1RG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1562_10 : ~halts (TM_from_str "1RB0LB_0RC1RG_0RD1LA_1RE0LE_0LF0RA_1LD1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1562_11 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LC_0LE0LE_1RF1LB_1RA---_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_1562_12 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LC_0LE0RA_1LA0LF_1LA---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1RD0RC_0RE0LA_1RA0RF_1RA---_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_1562_13 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LC_0LE0RA_1LA0LF_1LA---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1RD0RC_0RE0LA_1RA0RF_1RA---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1562_14 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LC_0LE0RA_1RF1LB_1RA---_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
