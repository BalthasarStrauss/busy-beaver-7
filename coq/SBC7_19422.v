(* SBC7_19422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19422_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0RG0RF_0LA---_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0LG0LF_0RA---_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_1LA0LF_0RA---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_1RA0RF_0LA---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0LE0RG_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0RE0LG_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0LE1RB_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0RE1LB_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19422_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0LE1RD_1LG1LF_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0RE1LD_1RG1RF_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19422_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0LE1RG_1LB1LF_0LA0RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0RE1LG_1RB1RF_0RA0LF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0RE1RG_0LF1LF_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0LE1LG_0RF1RF_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA0LE_0RF---_1RG0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA0RE_0LF---_1LG0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19422_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA0LG_0RF---_1RG0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA0RG_0LF---_1LG0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA0LG_0RF0LB_1RE0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA0RG_0LF0RB_1LE0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA1RE_0RF0LB_---0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA1LE_0LF0RB_---0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA1RG_0RE0RF_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA1LG_0LE0LF_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19422_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA1RG_0RF---_---0RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA1LG_0LF---_---0LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19422_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA1RG_0RF---_0RD0LE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA1LG_0LF---_0LD0RE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
