(* SBC7_13657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_0LG0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_0RG0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_0RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_0LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_0RG0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_0LG0LA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_1RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_1LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_1RB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_1LB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LG_---0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RG_---0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LG_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RG_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LG_1RB0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RG_1LB0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13657_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1RE1RC_0LF---_0RA0LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1LE1LC_0RF---_0LA0RG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13657_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LF_0LE0RA_1LA1LE_0RA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RF_0RE0LA_1RA1RE_0LA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13657_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RA_0LE0RC_0LG1RF_0LA---_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13657_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0LG_1RF1LC_1LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0RG_1LF1RC_1RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13657_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RG_1LE---_1RE1LF_0RB0LA_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13657_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LC_0LE1RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RC_0RE1LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13657_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LG_0LE0LE_1RA1LC_0LA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RG_0RE0RE_1LA1RC_0RA1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
