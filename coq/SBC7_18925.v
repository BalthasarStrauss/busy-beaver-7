(* SBC7_18925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18925_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RD1LE_---0LF_0LG0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18925_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RD1LE_---0LF_0LG1LB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18925_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RD1LE_---0LF_0LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18925_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RC1LE_0LD0LF_1LB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18925_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18925_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0RA_0LE---_1LF0LA_1RC1RE_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_18925_06 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE1RD_---1RE_0LF0RE_0RA0LB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18925_07 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_0LE0RB_1RF0LA_0RA0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18925_08 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0LF_1LF0LE_0RF1LD_1RA1RG_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18925_09 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0LG_1LF0RE_1RD1LE_0RE1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD0RG_1RF0LE_1LD1RE_0LE1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18925_10 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0LG_1LF0RE_1RD1LE_1RD1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD0RG_1RF0LE_1LD1RE_1LD1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18925_11 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0LG_1LF0RE_1RD1LF_1RD1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD0RG_1RF0LE_1LD1RF_1LD1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18925_12 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RF_1RF0LE_0RG0LF_0RG1LA_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18925_13 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RG_1RG0LE_0RF0LE_1LC1RD_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_18925_14 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_0LG1LE_0LF1LF_1LC0RA_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1;0] [1] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
