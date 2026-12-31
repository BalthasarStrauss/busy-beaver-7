(* SBC7_13679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13679_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_---0RG_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13679_01 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_---0RG_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13679_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_1RG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13679_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_1RG0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13679_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RF0RG_1RB---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13679_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RF0RG_1RB---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13679_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RF0RG_1RC---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE0RA_1RG1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE0LA_1LG1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE0RE_0RA1LF_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE0LE_0LA1RF_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0RG_1RA1RE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13679_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1LA_0LE0RF_1LG1LF_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1RA_0RE0LF_1RG1RF_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13679_11 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1LA_0LE0RF_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1RA_0RE0LF_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1LA_0LE1RG_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1RA_0RE1LG_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_13 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_0RG1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_0LG1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13679_14 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1RA1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
