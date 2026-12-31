(* SBC7_15015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15015_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0RC_1LE---_1RA0LG_0RB0LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RD0LC_1RE---_1LA0RG_0LB0RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15015_01 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0RC_1LE---_1RA0LG_0RB0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RD0LC_1RE---_1LA0RG_0LB0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15015_02 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0RC_1LE---_1RA0LG_0RB0LC_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RD0LC_1RE---_1LA0RG_0LB0RC_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_03 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE0RD_1RB1LC_1RA0LD_1RG---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15015_04 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LF0LD_0LE1RE_1LF---_0RG0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RF0RD_0RE1LE_1RF---_0LG0LC_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15015_05 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RA0LD_1RE0LE_1RB0LG_1RD---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15015_06 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RD0LC_0LE1RE_0LF1RG_1RE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0LD0RC_0RE1LE_0RF1LG_1LE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_07 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RG0LD_1RE0LE_1RB0LA_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RG0LD_1RE0LE_1RB0LE_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_09 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RG0LD_1RE0LE_1RB1LG_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_10 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RG0LD_1RE0LE_1RB1RG_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_11 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0RE0LG_0LC0RA_1RD---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_12 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0RE0LG_0LC0RA_1RD---_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15015_13 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LC_0RE1RA_0LB1RA_0RG---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15015_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LD_0RE0LF_1RA0RG_1LB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_1LD0RD_0LE0RF_1LA0LG_1RB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
