(* SBC7_2623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_2623_00 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_1LE1RG_1LA0LF_0RD---_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_1RE1LG_1RA0RF_0LD---_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2623_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_1LE1RG_1LA1LF_1LA---_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_1RE1LG_1RA1RF_1RA---_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_2623_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_2623_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_2623_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_2623_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_2623_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RG_1LE0RA_1LA1LF_0LA---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LG_1RE0LA_1RA1RF_0RA---_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_2623_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RG_1LE0RA_1LA1LF_0LA---_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LG_1RE0LA_1RA1RF_0RA---_0LC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_2623_08 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RG_1LE0RA_1LA1LF_0LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LG_1RE0LA_1RA1RF_0RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_2623_09 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD---_1LE0LG_0LF1RF_1RC0RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_2623_10 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD---_1LE0RG_1LA0LF_1LF0LE_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD---_1RE0LG_1RA0RF_1RF0RE_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1;0;1] [0;1;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_2623_11 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD---_1LE0RG_1LA0LF_1LF0LE_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD---_1RE0LG_1RA0RF_1RF0RE_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1;0;1] [0;1;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2623_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1LD_1RF1RD_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2623_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1LD_1RF1RD_1RB0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2623_14 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1LD_1RF1RD_1RD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
