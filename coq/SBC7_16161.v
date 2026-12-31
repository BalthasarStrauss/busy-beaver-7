(* SBC7_16161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1RB_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1LB_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1RF_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1LF_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16161_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF0LE_1RG0LB_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16161_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF0LE_1RG0LB_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16161_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF0LE_1RG1LD_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16161_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF0LE_1RG1LD_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16161_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF1RG_0LB0LE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16161_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_0RF1RG_1LD0LE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA---_0LF0LA_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA---_0RF0RA_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA---_0LF0LF_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA---_0RF0RF_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA0RE_0LF1LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA0LE_0RF1RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16161_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RC_0LA1RG_1LF0RB_0LA0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LC_0RA1LG_1RF0LB_0RA0RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16161_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RF_0LA0LF_1LD0RB_0LA1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LF_0RA0RF_1RD0LB_0RA1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_16161_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RF_0LA1LG_0LC0RA_0LE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LF_0RA1RG_0RC0LA_0RE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16161_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RG_0LA---_0LF0RB_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LG_0RA---_0RF0LB_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
