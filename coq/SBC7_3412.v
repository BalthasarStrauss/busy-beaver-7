(* SBC7_3412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_0RF0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_0RF0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_1RA0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RC_1LA0RB_1LF1LA_1RA1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3412_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RE_0LA1LD_1LF0RA_1LA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LE_0RA1RD_1RF0LA_1RA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3412_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RE_0LE0LE_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3412_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RE_0LE0RF_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3412_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RE_0LE1LC_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3412_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RF_0LA1LD_1LD1LB_1LB1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LF_0RA1RD_1RD1RB_1RB1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3412_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RF_0LA1LD_1LD1LB_1LF1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LF_0RA1RD_1RD1RB_1RF1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3412_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RG_0LA1LD_1LF0RA_1LA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LG_0RA1RD_1RF0LA_1RA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RG_1LA0RB_1LF0LA_0RF0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_3412_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RG_1LA0RB_1LF0RE_0RF0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
