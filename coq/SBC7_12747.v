(* SBC7_12747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1RE1RF_0RF0LB_0LA1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12747_01 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LB1RD_0RF1LE_---0LF_1LA0LD_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RB1LD_0LF1RE_---0RF_1RA0RD_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12747_02 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LE---_1RF1LE_1RG0RC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_03 : ~halts (TM_from_str "1RB0LA_1LC1LE_1RA0LD_0RE1RG_0LC0RF_1RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_04 : ~halts (TM_from_str "1RB0LA_1LC1LE_1RF0LD_0RE1RG_0LC0RF_1RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RD0LD_0RE0LA_0LF0RG_1RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RF0LD_0RE0LA_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_1LG0RF_1RG0RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_1LG0RF_1RG0RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LD0RB_---0RF_1RG0RD_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_10 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_11 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LF0RD_0RE0LE_0RB0LC_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_12 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12747_13 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12747_14 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RG_1RE1LD_1LB0LF_0RB0LG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
