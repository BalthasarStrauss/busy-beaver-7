(* SBC7_14716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_00 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE1LG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_01 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE1LG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_02 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE0RG_1LB1RC_0RE1LG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_03 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE1RB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_04 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE1RG_1LB1RC_0RE1LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_05 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_0LE1RF_0RF0LB_1LG1LA_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_0RE1LF_0LF0RB_1RG1RA_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14716_06 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_1LE0RG_0LC0LB_0RD0LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14716_07 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_1LE1RF_0LC0LB_0RD1RG_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_1RE1LF_0RC0RB_0LD1LG_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_08 : ~halts (TM_from_str "1RB0RD_0LC---_1RG1LD_0LE1LG_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LG1RD_0RE1RG_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10010 d1=10110 d1a=101 *)
Lemma sbc7_14716_09 : ~halts (TM_from_str "1RB0RD_0LC0LA_1RA1LC_1RE1LB_1RC0RF_1RG0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [1] [0] [0;1;1] [0] [1;0;0;1;0] [1;0;1;1;0] [0;1;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14716_10 : ~halts (TM_from_str "1RB0RD_0LC0LA_1RD0LD_0RE1LB_1LB1RF_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14716_11 : ~halts (TM_from_str "1RB0RD_0LC0LB_---0RD_1LE1RD_1LF1LG_1RD0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_---0LD_1RE1LD_1RF1RG_1LD0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14716_12 : ~halts (TM_from_str "1RB0RD_0LC0LB_0LF1LD_0RE1RA_1LG0RC_1RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_0RF1RD_0LE1LA_1RG0LC_1LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14716_13 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LB_0RE0RG_1LG1RF_0RA---_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14716_14 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1LD_1LE0LG_0LC1RB_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1RD_1RE0RG_0RC1LB_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
