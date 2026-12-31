(* SBC7_15190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15190_00 : ~halts (TM_from_str "1RB0RG_1LC0RG_0RE1RD_1LF0RE_0RB0LD_1RA1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_01 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LD0RC_1RE1LF_0RB0LC_0LE0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RD0LC_1LE1RF_0LB0RC_0RE0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15190_02 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LD0RC_1RE1LF_0RB0LC_0LE0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RD0LC_1LE1RF_0LB0RC_0RE0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15190_03 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LD1LD_0LE0LC_1RF1LB_0RA1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RD1RD_0RE0RC_1LF1RB_0LA1RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15190_04 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LD1LD_0LE0LC_1RF1LB_0RA1LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RD1RD_0RE0RC_1LF1RB_0LA1RF_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_05 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LE0LD_0RE---_1RF1LG_0RB0LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RE0RD_0LE---_1LF1RG_0LB0RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_06 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LE0RD_---0LE_1RF1LG_0RB0LC_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0RE0LD_---0RE_1LF1RG_0LB0RC_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15190_07 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LE0RD_0LC1RC_1RF1LD_0RA---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15190_08 : ~halts (TM_from_str "1RB0RG_1LC1LA_0RA0LD_1LE---_1RF0LF_0LC0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0LA0RD_1RE---_1LF0RF_0RC0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_09 : ~halts (TM_from_str "1RB0RG_1LC1LA_0RA0LD_1LE---_1RF0LF_0LC0RF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0LA0RD_1RE---_1LF0RF_0RC0LF_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15190_10 : ~halts (TM_from_str "1RB0RG_1LC1LA_0RA0LD_1LE---_1RF0LF_0LC0RF_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_0LA0RD_1RE---_1LF0RF_0RC0LF_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_11 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LB_0LA0RE_1RF1LA_0RD0RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15190_12 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RE0LD_1RE0LE_0LF0RA_---0LG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1LE0RD_1LE0RE_0RF0LA_---0RG_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A G D [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_13 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RF0LD_0RE0LF_0LC0RA_1RB0LA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15190_14 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RF0LD_0RE0LF_0LC0RA_1RB1LC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
