(* SBC7_18041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18041_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0LB0LA_1RE1RA_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18041_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB0LB_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18041_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RG1RA_0RA1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18041_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_0RE0LA_0RB1RD_---1RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18041_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0LD_0LE---_0RF1LB_0LC1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0RD_0RE---_0LF1RB_0RC1LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18041_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_0RB0LA_0LF---_1RD1LB_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RF1LD_0LB0RA_0RF---_1LD1RB_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18041_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA0LD_0LB0LA_1RE1RF_1RB---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=0000 d1a=01 *)
Lemma sbc7_18041_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA0LD_0LE---_0LF0RA_0RB0LC_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA0RD_0RE---_0RF0LA_0LB0RC_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [0;1] [0] [1;0;0;0] [0;0;0;0] [0;1;0;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18041_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_0LE---_1RF1LB_0RB1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_0RE---_1LF1RB_0LB1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18041_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_0LE---_1RF1LB_0RB1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_0RE---_1LF1RB_0LB1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18041_10 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD1LC_1RE0LB_1RA0RF_0RG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_0RD1RC_1LE0RB_1LA0LF_0LG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18041_11 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD1LC_1RE0LB_1RA0RF_0RG---_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_0RD1RC_1LE0RB_1LA0LF_0LG---_1LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18041_12 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LG1RD_0RB0LA_0RF---_0LC0RC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_0RG1LD_0LB0RA_0LF---_0RC0LC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18041_13 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LF1RD_0RB0LA_0LF---_1RD1LB_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0RF1LD_0LB0RA_0RF---_1LD1RB_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18041_14 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LF1RD_0RB0LA_0LF0RC_1RD1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0RF1LD_0LB0RA_0RF0LC_1LD1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
