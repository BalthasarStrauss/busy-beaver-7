(* SBC7_15849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15849_00 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RF0RD_1LA0LF_1LC0RC_0LG1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0LF0LD_1RA0RF_1RC0LC_0RG1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15849_01 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0LB---_1LF0LD_0RG0RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_0RB---_1RF0RD_0LG0LE_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C A [0] [0] [1;0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15849_02 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA1LG_1LF0RC_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA1RG_1RF0LC_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15849_03 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0LE0LB_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA1LD_0RE0RB_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15849_04 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0RB0RA_0RF0LG_1RD0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15849_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0RB0RA_0RF1LG_1RD0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15849_06 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0RE0LB_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA1LD_0LE0RB_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15849_07 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0RE1LG_1LF0RC_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA1LD_0LE1RG_1RF0LC_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15849_08 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG0RD_1LA0RG_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RG0LD_1RA0LG_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15849_09 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG0RD_1LA1LA_1RF0LC_1RD0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15849_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG0RD_1LA1LF_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RG0LD_1RA1RF_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15849_11 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG0RD_1LA1RB_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RG0LD_1RA1LB_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15849_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG1RD_0RE1LB_0LF1RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RG1LD_0LE1RB_0RF1LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15849_13 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RA0LD_1LA0RF_1LD1RC_0LG0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1LA0RD_1RA0LF_1RD1LC_0RG0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15849_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LA1RD_0RE1LB_1LC0RC_0RB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_0RA1LD_0LE1RB_1RC0LC_0LB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
