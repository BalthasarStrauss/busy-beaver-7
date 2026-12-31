(* SBC7_19730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19730_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_0LC0RC_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_0RC0LC_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19730_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_1RC0LC_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_1LC0RC_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19730_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_1RC0LC_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_1LC0RC_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19730_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1RE_1LF0LA_0LC0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1LE_1RF0RA_0RC0LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19730_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1RE_1LF0LA_1RC0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1LE_1RF0RA_1LC0RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19730_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA---_0LF0LF_1LA0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA---_0RF0RF_1RA0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19730_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA0LG_0LF---_1LC0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA0RG_0RF---_1RC0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19730_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1LB_0LF0LB_1RG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1RB_0RF0RB_1LG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19730_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LF_1LF1RB_1LD---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RF_1RF1LB_1RD---_1RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19730_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_1LA---_1LF0LD_0LA0LF_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_1RA---_1RF0RD_0RA0RF_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19730_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LF_0LA0LC_1LC1RB_0RG---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RF_0RA0RC_1RC1LB_0LG---_1RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19730_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LF_0LF0RD_1LD0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19730_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LF_0LF0RD_1LD0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_19730_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LF_0RF1RD_1RG1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19730_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_1LA---_1LF1LB_0LA0LD_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LE_1RA---_1RF1RB_0RA0RD_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
