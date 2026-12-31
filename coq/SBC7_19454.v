(* SBC7_19454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RG_0RE0LF_1LF0RF_0LA---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LG_0LE0RF_1RF0LF_0RA---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LB0LE_0LA1RF_0RG---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RB0RE_0RA1LF_0LG---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19454_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LG_1LA1RF_1RD0RE_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19454_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LG_1LA1RF_1RD1LC_0RC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_19454_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1RG_1LE1LF_0RD0RB_0LA---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LE_0LA1RB_0RF1LG_0RD0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RE_0RA1LB_0LF1RG_0LD0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA0RF_0LG---_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA0LF_0RG---_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA1LF_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA1RF_0RF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA1LF_0LG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA1RF_0RG---_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA1LF_0LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA1RF_0RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA1LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA1RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RA1LF_1RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LA1RF_1LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0LE_0RF1LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0RE_0LF1RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19454_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA0RE_0LA1LF_0LG---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA0LE_0RA1RF_0RG---_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
