(* SBC7_1348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1348_00 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RG_0LA1LF_1LA---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LG_0RA1RF_1RA---_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1348_01 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RF_1LE0LB_0LA1LE_0LB1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LF_1RE0RB_0RA1RE_0RB1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1348_02 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1LF1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1RF1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1348_03 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1RC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1LC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1348_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1RE1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1LE1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1348_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RF_1LE0LC_0LA1LE_0LB1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LF_1RE0RC_0RA1RE_0RB1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_1348_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD---_1LE0LE_0LG0LF_0LE1LC_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD---_1RE0RE_0RG0RF_0RE1RC_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1348_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LC_0LE0LC_1RF1LB_1RA---_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1348_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LC_0LE0LE_1RF1LB_1RA---_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1348_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LC_0LE0RA_1RF1LB_1RA---_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_1348_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LC_1LE0LE_1LA1RF_---0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD0RC_1RE0RE_1RA1LF_---0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1348_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LE_0LA0RE_0RF0RE_1RA1LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_1348_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LF_1LE---_1LA1RC_1LF0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD0RF_1RE---_1RA1LC_1RF0RE_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1348_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0RE_0LA0LE_1RF0LC_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1348_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0RE_0LA0RB_1LF0LC_1RF0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
