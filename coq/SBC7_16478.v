(* SBC7_16478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_00 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE0RC_0RF1LG_1LC0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE0LC_0LF1RG_1RC0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_01 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE0RC_0RF1RC_1LC0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE0LC_0LF1LC_1RC0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_02 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE1RB_0RF1LG_1LC0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE1LB_0LF1RG_1RC0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_03 : ~halts (TM_from_str "1RB1LG_0LC---_0LA1RD_0RE0LB_1LF0RC_0LA0RD_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA1LD_0LE0RB_1RF0LC_0RA0LD_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16478_04 : ~halts (TM_from_str "1RB1LG_0LC---_0LA1RD_0RE0LC_1LF0RF_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA1LD_0LE0RC_1RF0LF_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_16478_05 : ~halts (TM_from_str "1RB1LG_0LC---_0LE0RD_1RE0RA_1LF0RG_1LD1LE_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RE0LD_1LE0LA_1RF0LG_1RD1RE_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_06 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1LD_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1RD_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_07 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1LD_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1RD_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16478_08 : ~halts (TM_from_str "1RB1LG_0LC---_0LG1RD_0RE0RC_1LF0RG_0LA0LB_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RG1LD_0LE0LC_1RF0LG_0RA0RB_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B G [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_09 : ~halts (TM_from_str "1RB1LG_0LC---_0RA1RD_0RE0LF_1LF1RD_0LA0RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LA1LD_0LE0RF_1RF1LD_0RA0LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_10 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RC_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_11 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1LC_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1RC_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1LC_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1RC_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16478_13 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1RD_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1LD_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16478_14 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1LC_1RA1RE_1RF0RF_0LG1RC_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
