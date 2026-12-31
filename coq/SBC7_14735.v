(* SBC7_14735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_00 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RF_0LE0RB_1RB1RC_1RG---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_01 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RF_0LE1LF_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_02 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RG_0LE---_1LF1LF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_14735_03 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LB0RD_0LE1RA_1RF---_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RB0LD_0RE1LA_1LF---_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_14735_04 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LB0RD_1LE1RA_1LF---_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RB0LD_1RE1LA_1RF---_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_05 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD---_0LE0RA_1RG1LF_0LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD---_0RE0LA_1LG1RF_0RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14735_06 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD---_1RE1LG_1RF0RE_1LD1RA_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_07 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RA_0LE---_1RG1LF_0LB1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LA_0RE---_1LG1RF_0RB1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_08 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RD_0LE0RD_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_09 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RD_0LE1RG_0RG1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LD_0RE1LG_0LG1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_10 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_11 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14735_12 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB1LB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB1RB_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_13 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14735_14 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
