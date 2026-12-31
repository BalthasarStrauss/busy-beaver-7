(* SBC7_14756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14756_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0RE1RC_1LC1RF_1RG0LD_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14756_01 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14756_02 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14756_03 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14756_04 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_0LE0LF_0RE1LF_1RC0LG_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_0RE0RF_0LE1RF_1LC0RG_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14756_05 : ~halts (TM_from_str "1RB0RD_1LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_14756_06 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_1RE1LG_1RA0RF_0RA0LC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_1LE1RG_1LA0LF_0LA0RC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C E [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14756_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1LD_0LE1LG_1RE1LF_0LG0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RE1RD_0RE1RG_1LE1RF_0RG0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14756_08 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14756_09 : ~halts (TM_from_str "1RB0RD_1LC---_1RA0LD_0LE0RF_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA0RD_0RE0LF_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14756_10 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LC_1RE0LG_1LD0RF_1RA0LC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14756_11 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0RA_1LE1RF_0LF0RF_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14756_12 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0RA_1RC0LB_1LF0LA_1LG1LF_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LE0LA_1LC0RB_1RF0RA_1RG1RF_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14756_13 : ~halts (TM_from_str "1RB0RD_1LC---_1RF0LD_0LE0RC_0RC0LB_1LE1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LF0RD_0RE0LC_0LC0RB_1RE1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14756_14 : ~halts (TM_from_str "1RB0RD_1LC---_1RF0LD_0LE0RD_0RC0LB_1LE1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LF0RD_0RE0LD_0LC0RB_1RE1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
