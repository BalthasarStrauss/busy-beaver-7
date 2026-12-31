(* SBC7_15451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RF_1RF---_0LG0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LF_1LF---_0RG0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RF_1RF---_0LG0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LF_1LF---_0RG0RB_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RF_1RF0RG_1LE0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LF_1LF0LG_1RE0RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_0RD---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_0LD---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_0RD0LE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_0LD0RE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_0RD0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_0LD0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_0RD0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_0LD0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1LA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1RA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1LE0RD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1RE0LD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1LE0RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1RE0LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1LE0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1RE0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1LG0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1RG0LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_0RF---_1RB0RF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_0LF---_1LB0LF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15451_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LE_0LA1RG_1RF---_0LF0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RE_0RA1LG_1LF---_0RF0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_15451_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LF_0LE1RG_1LA0RF_1RG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0RF_0RE1LG_1RA0LF_1LG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E C [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
