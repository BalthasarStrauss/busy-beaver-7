(* SBC7_9679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9679_00 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LG_0LA---_1RA0LD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RG_0RA---_1LA0RD_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9679_01 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1RE_0LA1RG_1LE0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1LE_0RA1LG_1RE0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9679_02 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1RG_0LA0RA_0LD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1LG_0RA0LA_0RD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9679_03 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1RG_0LA0RA_0LD1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1LG_0RA0LA_0RD1RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9679_04 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1RG_0LA0RA_0LD1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1LG_0RA0LA_0RD1RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9679_05 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9679_06 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9679_07 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RA_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LA_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9679_08 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RF0RD_1LA---_0RA1LB_0RG0RE_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9679_09 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RF1LD_1LE0RE_0LC1RG_0RD---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1LF1RD_1RE0LE_0RC1LG_0LD---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9679_10 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9679_11 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9679_12 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RF1RD_1LB---_0RD1LB_1RG0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9679_13 : ~halts (TM_from_str "1RB1LF_0LC0LF_---1RD_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9679_14 : ~halts (TM_from_str "1RB1LF_0LC0LF_0LD1RD_0RE---_1LF1RA_0LA0RG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
