(* SBC7_17938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17938_00 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0LG_0LE0LD_0RF1LC_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0RG_0RE0RD_0LF1RC_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17938_01 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RF_0LE0LF_1RB1LC_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LF_0RE0RF_1LB1RC_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17938_02 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RF_0LE0LF_1RB1LC_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LF_0RE0RF_1LB1RC_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17938_03 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_1LG1RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17938_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA0LE_1RD0RF_0RB---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17938_05 : ~halts (TM_from_str "1RB0LA_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17938_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB0LD_1LB0LF_0RA1RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB0RD_1RB0RF_0LA1LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17938_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB0LD_1LB0LF_0RA1RC_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB0RD_1RB0RF_0LA1LC_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17938_08 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LE_1LE1LB_0LG0RF_0RA1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RE_1RE1RB_0RG0LF_0LA1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17938_09 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1LG_1LE0RA_1LF1LC_0LB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD1RG_1RE0LA_1RF1RC_0RB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17938_10 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0LB_1LE1LB_0LF1LE_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0RB_1RE1RB_0RF1RE_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17938_11 : ~halts (TM_from_str "1RB0LB_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17938_12 : ~halts (TM_from_str "1RB0LB_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA1LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17938_13 : ~halts (TM_from_str "1RB0LB_0LB0RC_1RD1LG_0LE0RF_1LC0LE_1RA---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1LD1RG_0RE0LF_1RC0RE_1LA---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17938_14 : ~halts (TM_from_str "1RB0LB_0LC---_0LE0LD_0RE0RA_1RF1LG_0RG1LD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RE0RD_0LE0LA_1LF1RG_0LG1RD_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
