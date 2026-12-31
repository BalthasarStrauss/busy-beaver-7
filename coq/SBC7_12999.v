(* SBC7_12999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12999_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD0LD_0LE0RA_1LG0LF_1LG---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD0RD_0RE0LA_1RG0RF_1RG---_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12999_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RA_0LE0RG_---1LF_0LA1RD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RF_1RE0LF_0LD---_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12999_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RG_1LE1LE_0LA0RF_0RC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12999_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RG_1LE1RD_0LA0RF_0RC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12999_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RF_1LF0LA_1RB0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LF_1RF0RA_1LB0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12999_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RF_1LF0LA_1RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LF_1RF0RA_1LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12999_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RF_1LF0LA_1RB1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LF_1RF0RA_1LB1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_12999_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD---_0RE0RF_1LE0LF_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD---_0LE0LF_1RE0RF_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0LA0RF_---0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0LA0RF_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0RA0RF_---0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0RA0RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LB_0RD0RF_---0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12999_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LB_0RD0RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
