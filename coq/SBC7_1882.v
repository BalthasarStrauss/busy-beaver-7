(* SBC7_1882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_1882_00 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD0RG_1LE0LB_1LF0LE_0LA1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1LD0LG_1RE0RB_1RF0RE_0RA1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1882_01 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1882_02 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1882_03 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1LG_1LE1RA_---0LF_0LA1LD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1882_04 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1RE_1LE---_0RF0LA_1RG0RB_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1882_05 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1RE_1LE---_0RF0LA_1RG0RB_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1882_06 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1RE_1LE---_0RF0LA_1RG0RB_1LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1882_07 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1RE_1LE---_0RF0LA_1RG0RB_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1882_08 : ~halts (TM_from_str "1RB0LC_0RC0LD_0LD0RG_1LE1LG_1LF0RE_1LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_0RD0LG_1RE1RG_1RF0LE_1RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1882_09 : ~halts (TM_from_str "1RB0LC_0RC0LD_0LD1LD_1LA1RE_0RF---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1882_10 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RE_0LE0RF_1RB1LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1882_11 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RF_0LE0RE_1RG1LF_0RA0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_1882_12 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD0RG_0LE0RF_0LA1LF_1LE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD0LG_0RE0LF_0RA1RF_1RE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1882_13 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD1LF_1RE0RD_1LA0LG_0RF0LE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1882_14 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD0LA_1LE1RF_1LF0RA_1RA0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
