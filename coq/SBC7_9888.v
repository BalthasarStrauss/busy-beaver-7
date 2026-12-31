(* SBC7_9888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9888_00 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1LF_1LA0LD_1LG1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1RF_1RA0RD_1RG1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9888_01 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9888_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9888_03 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LF_1RE1RF_1LA1RG_0LE0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9888_04 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD---_1LE1RF_1LG0RA_0LE0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0RD---_1RE1LF_1RG0LA_0RE0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9888_05 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD---_1LE1RF_1LG0RA_0LE1RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0RD---_1RE1LF_1RG0LA_0RE1LC_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9888_06 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD---_1RE0RD_1LA1RG_1RA0LE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9888_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD0RE_1LE---_0LA1RB_0LG1LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0RD0LE_1RE---_0RA1LB_0RG1RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9888_08 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD0RE_1LE---_0LA1RB_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0RD0LE_1RE---_0RA1LB_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9888_09 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD---_1RE0LB_1LA1RG_0LE0LE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9888_10 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD---_1RE0LB_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9888_11 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD---_1RE0RD_1LA1RG_0LE0LE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9888_12 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD---_1RE0RD_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9888_13 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0LA_1RE---_1LA0RG_0LE1RE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_0LD0RA_1LE---_1RA0LG_0RE1LE_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9888_14 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0RB_1RE1RA_0LA0LA_0LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
