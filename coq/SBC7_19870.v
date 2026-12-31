(* SBC7_19870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19870_00 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RD1LG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LD1RG_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_19870_01 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19870_02 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RA_1LE---_0LF1LE_0LG0LD_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0LA_1RE---_0RF1RE_0RG0RD_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19870_03 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RA_1LE---_0LF1LE_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0LA_1RE---_0RF1RE_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19870_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RA_1LE---_0LF1LE_0LG0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0LA_1RE---_0RF1RE_0RG0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19870_05 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LC1LG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19870_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD---_1RE1RG_1LA0RD_0RG1LF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19870_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD1LF_1LE0RG_1LA1RE_0RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_0RD1RF_1RE0LG_1RA1LE_0LD0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19870_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RF_0RE1RD_1LC---_0LA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LF_0LE1LD_1RC---_0RA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19870_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RF_0RE1RD_1LC---_0LA0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LF_0LE1LD_1RC---_0RA0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19870_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_1RG0LA_1RC0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_19870_11 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD---_1LA0RG_1LE1LA_0LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD---_1RA0LG_1RE1RA_0RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19870_12 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1LB0RA_1LF0LE_0LG---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1RB0LA_1RF0RE_0RG---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19870_13 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1LB0RG_1LF0LE_0LG---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1RB0LG_1RF0RE_0RG---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19870_14 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1LB1LB_1LF0LE_0LG---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1RB1RB_1RF0RE_0RG---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
