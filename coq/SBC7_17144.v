(* SBC7_17144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_00 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LC1LD_1LE0LG_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_01 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LC1LD_1LE0LG_1RA0RB_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_02 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17144_03 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LF0RD_1RE0LC_1LF0LA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RD_0RF0LD_1LE0RC_1RF0RA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_04 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LG1LD_1LE0LG_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_05 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LG1LD_1LE0LG_1RA0RB_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_06 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LG1LD_1LE0LG_1RA0RB_1RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_07 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_08 : ~halts (TM_from_str "1RB1RF_0LC1LD_0RG1LD_1LE0LG_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_09 : ~halts (TM_from_str "1RB1RF_0LC1LD_0RG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17144_10 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LB1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17144_11 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LG0LD_0LE0RA_1LA1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RD_1RG0RD_0RE0LA_1RA1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17144_12 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA1LB_0LE1RC_1RC---_0RA0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17144_13 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RD1LB_0RE0RG_1LB1RA_0RG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17144_14 : ~halts (TM_from_str "1RB1RF_0LC1LE_0LD1LB_1RA0LA_0RF0RE_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_0RD1RB_1LA0RA_0LF0LE_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.
