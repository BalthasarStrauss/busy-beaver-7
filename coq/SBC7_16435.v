(* SBC7_16435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16435_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0RG0LC_1RC---_0RD1RC_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16435_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LG_0RF1RC_1LD1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RG_0LF1LC_1RD1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16435_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA---_1RF1LE_0LC0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA---_1LF1RE_0RC0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16435_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA---_1RF1LE_0LC0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA---_1LF1RE_0RC0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16435_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LA0RG_1RF1LE_0LC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RA0LG_1LF1RE_0RC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16435_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1RE---_1RB1LA_0LB0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1LE---_1LB1RA_0RB0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16435_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1RE---_1RB1LA_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1LE---_1LB1RA_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16435_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LA_1RA1RA_0RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RA_1LA1LA_0LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16435_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RB0RA_1LC1RG_0LE---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1LB0LA_1RC1LG_0RE---_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16435_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1LA1RG_1RB0RE_0RG0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RD_1RA1LG_1LB0LE_0LG0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16435_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1LA1RG_1RB0RE_0RG0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RD_1RA1LG_1LB0LE_0LG0LE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16435_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1RD_1LE1LE_0RB1LA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1LD_1RE1RE_0LB1RA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16435_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16435_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RG_0RA0LA_0LG---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LG_0LA0RA_0RG---_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16435_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
