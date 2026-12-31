(* SBC7_19106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19106_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0LA1RE_1RF1LA_0RD0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_19106_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0LD1RE_1RA1RC_0RE---_1LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0RB0RE_1RA1RE_0RD---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0RE0RE_1RA0LB_0RD---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0RE0RE_1RA0LG_0RD---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_19106_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1RA1RE_1RA1RC_0RE---_1LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19106_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LA_---0RA_1LF0LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RA_---0LA_1RF0RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LC_---0RA_1LF0LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RC_---0LA_1RF0RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LG_0LG0RA_1RE---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RG_0RG0LA_1LE---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LG_0RA0RA_1RE---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RG_0LA0LA_1LE---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LG_0RA0RA_1RE---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RG_0LA0LA_1LE---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB1LG_0RA1RA_1RB---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE0RD_1RB1RG_0LA1LA_1LB---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19106_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE0LF_1LA0LG_0RE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE0RF_1RA0RG_0LE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
