(* SBC7_16174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16174_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LC1RD_1RF0LA_0LA1LF_0RC1RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16174_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LC_0LA1RB_0LF1LD_0RC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RC_0RA1LB_0RF1RD_0LC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16174_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LF_0LA0RD_0LB1LB_1RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RF_0RA0LD_0RB1RB_1LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16174_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_0LC0LC_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_0RC0RC_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16174_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_0LC0LG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_0RC0RG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16174_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LE0RA_1LA0RF_0LD0LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RE0LA_1RA0LF_0RD0RF_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16174_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1RA0LC_0RD0RF_0LD1LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16174_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0LG_0LF---_1LC0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0RG_0RF---_1RC0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16174_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0LG_0LF---_1LC1LC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0RG_0RF---_1RC1RC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16174_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0LG_0LF---_1RE1LC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0RG_0RF---_1LE1RC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16174_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0LG_0LF---_1RG1LC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0RG_0RF---_1LG1RC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16174_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0RA_0LF---_1LC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0LA_0RF---_1RC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16174_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0RA_0LF0LF_1LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0LA_0RF0RF_1RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16174_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0RD_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0LD_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16174_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0RG_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0LG_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
