(* SBC7_19705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19705_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0RA0LA_0LA1RD_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0RA0LA_0LA1RD_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0RA1LE_0LA1RG_---0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0RD1LE_0LA1RG_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19705_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0RD1LE_0LA1RG_---0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA0RB_1LD1RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA0LB_1RD1LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0RE0RD_0LB1LF_0LA1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0LE0LD_0RB1RF_0RA1LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0RE0RG_0LB1LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0LE0LG_0RB1RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19705_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RC_1LA0RB_0LA0LG_1RB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LC_1RA0LB_0RA0RG_1LB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19705_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0LE0RA_1RB0LF_1RG1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19705_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RD_1LF1LB_0LB---_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LG_0RA0LD_1RF1RB_0RB---_1RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19705_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0RE_0LA1RF_0LD0LG_0RB---_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19705_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0RG_0RE1LC_1LF0LB_0LA1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0LG_0LE1RC_1RF0RB_0RA1LE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19705_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LA_0LA1RF_0LD0LG_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19705_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LA_0LA1RF_0LD0LG_0RB1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.
