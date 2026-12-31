(* SBC7_14251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14251_00 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RA0RD_0RE0LE_1LB1RF_0RB1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14251_01 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RE0LD_1LB0LF_1LE0RA_0RC---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1LE0RD_1RB0RF_1RE0LA_0LC---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14251_02 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RG1LD_0RE1RA_1LE0RA_1LB1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14251_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0RB_1LA1RD_0LG0RA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_---1RD_1RE0LB_1RA1LD_0RG0LA_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14251_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0RD_---1RE_0RF0RB_1LG0RA_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [1;0;1] [1] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14251_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0LD_0RB---_0RF1RD_1LG0RA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0RE0RD_0LB---_0LF1LD_1RG0LA_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14251_06 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA1LD_0LE---_0RB1RE_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RA1RD_0RE---_0LB1LE_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14251_07 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA1LD_0LE---_0RB1RE_0LG0RA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RA1RD_0RE---_0LB1LE_0RG0LA_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14251_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA1LD_0LE---_0RB1RG_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RA1RD_0RE---_0LB1LG_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14251_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RE0LD_1LA1RC_1LD1RB_0LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LE0RD_1RA1LC_1RD1LB_0RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14251_10 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RG1LD_1LE0RF_1LA---_1LE0LC_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LG1RD_1RE0LF_1RA---_1RE0RC_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14251_11 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LE1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RE1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14251_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0LC1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14251_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0LG1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14251_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF0LD_0RC0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
