(* SBC7_14179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14179_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LF_1LE---_1LF1LA_1RB0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RF_1RE---_1RF1RA_1LB0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14179_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LF_1LE0RG_0RA0LE_1LA0LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14179_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1LD1RE_1LF1LA_1RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1RD1LE_1RF1RA_1LB0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14179_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1LE---_1LD1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1RE---_1RD1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14179_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1LE---_1LE1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1RE---_1RE1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14179_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1LE---_1LF1LA_1RB0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1RE---_1RF1RA_1LB0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14179_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RB_0LE1RA_1LD0LA_0LA1LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14179_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RB_0LE1RA_1LD0LA_0LA1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14179_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RB_0LE1RA_1LD0LA_1RD1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14179_09 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LE_1LE0RG_0RA0LE_1LA0LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14179_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1RE0LG_0LC1RF_1LD0RA_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14179_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1RE0LG_0LF1RF_1LD0RA_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10001 d1=11101 d1a=111 *)
Lemma sbc7_14179_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1LE---_1RA1LC_1LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RA_1RE---_1LA1RC_1RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A G [0] [1] [1;1;1] [1] [1;0;0;0;1] [1;1;1;0;1] [1;1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14179_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14179_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0RA_1RC1LC_1RE0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
