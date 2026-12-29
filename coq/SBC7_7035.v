(* SBC7_7035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_00 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RE1LD_0LB1LG_1LB0RA_0RE0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LE1RD_0RB1RG_1RB0LA_0LE0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7035_01 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RG1LD_1LE---_1RF1LG_1LE0RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LG1RD_1RE---_1LF1RG_1RE0LC_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7035_02 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LG1LD_1RE0RD_1RF1RC_1LA---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_0RG1RD_1LE0LD_1LF1LC_1RA---_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_03 : ~halts (TM_from_str "1RB1LA_1LC0LG_0RB1LD_0LE---_1RF1LB_1LE0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_0LB1RD_0RE---_1LF1RB_1RE0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7035_04 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LD1LD_1LE---_1RF1LF_0LB0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1RD1RD_1RE---_1LF1RF_0RB0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7035_05 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LG1LD_1LE---_1RF1LF_0LB0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1RG1RD_1RE---_1LF1RF_0RB0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7035_06 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RA1LD_1LE---_1RF1LF_0LB0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LA1RD_1RE---_1LF1RF_0RB0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_07 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_0LE0LB_1LC1LB_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_0RE0RB_1RC1RB_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_08 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_0LE0LB_1LC1LE_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_0RE0RB_1RC1RE_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_09 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_0LE0LB_1LC1LE_1RE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_0RE0RB_1RC1RE_1LE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7035_10 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_0LE0RA_1LC1LB_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_0RE0LA_1RC1RB_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7035_11 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1LD_1LE---_1RF1LF_0LB0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1RD_1RE---_1LF1RF_0RB0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7035_12 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1RD_0LG1LE_1RC0RE_1LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RG_1LF1LD_0RG1RE_1LC0LE_1RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7035_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7035_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RA0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LA0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
