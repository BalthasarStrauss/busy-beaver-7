(* SBC7_14934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14934_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LC_1RD1RA_1RC0RG_---0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14934_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LC_1RE1RG_0RB1LA_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14934_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0RB0LG_1RD0LA_0RB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0LB0RG_1LD0RA_0LB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14934_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0RB0LG_1RF0LA_0RB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0LB0RG_1LF0RA_0LB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14934_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0RB0LG_1RF0LA_0RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0LB0RG_1LF0RA_0LB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14934_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_1LE0RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14934_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0RD_---1LB_1RA1RF_0RG0RA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14934_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1LD_0RA---_1RF0LC_1RG0RB_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RF1RD_0LA---_1LF0RC_1LG0LB_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14934_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1LD_0RE1LD_0LF0LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14934_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1RD_0RE1LD_0LF0LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14934_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14934_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14934_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14934_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14934_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
