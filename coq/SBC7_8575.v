(* SBC7_8575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RF_1LD1LF_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_1RD1RF_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF---_1LC0LD_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF---_1RC0RD_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0RG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RC0LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LC0RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RG0LD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LG0RD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8575_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LB_0RG0LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RB_0LG0RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LG_0RC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RG_0LC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8575_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RG_0LF0LG_1LC0LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LG_0RF0RG_1RC0RD_1LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
