(* SBC7_13227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13227_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RG_1LE0LA_0LA0RF_0RC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13227_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RA_0LF0LA_1RD0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LA_0RF0RA_1LD0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13227_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RF_1LF0LA_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LF_1RF0RA_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0LE_0LA0RG_0RF0RD_1RA1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0LE_0LA0RG_0RF0RD_1RA1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13227_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0RG_1LA---_0LF0RB_1RB0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD0LG_1RA---_0RF0LB_1LB0RC_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1LF_0RB1RG_0LA0LF_0RD---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0RA0RF_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0RE0RF_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13227_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0RG0RF_---0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LA_1RE0RF_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LE_0RF0RD_0RG0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LG_1RD0RF_---0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RB_0LA1LF_---1RG_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13227_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RB_0RA0RF_---1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
