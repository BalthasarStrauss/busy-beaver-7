(* SBC7_8965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0LG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0RG---_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0LG---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0RG---_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0LG---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0RG---_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0RG---_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0LG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0RG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_0RG---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_0LG---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_1LF0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_1RF0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_1LG---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_1RG---_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_1LG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_1RG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_1LG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_1RG---_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LD_1LG---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RD_1RG---_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8965_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LF_0LG---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RF_0RG---_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LF_0LG---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RF_0RG---_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LF_0LG---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RF_0RG---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8965_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA1RF_0LB1LF_0LG---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA1LF_0RB1RF_0RG---_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
