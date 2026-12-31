(* SBC7_17568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17568_00 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1LE1RB_0LA0LF_1LC0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD1RG_1RE1LB_0RA0RF_1RC0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17568_01 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0LA_1RE1RB_1LF0LF_1LG1LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0RA_1LE1LB_1RF0RF_1RG1RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17568_02 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RG_1LE0LE_0LF1RB_0RB1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LG_1RE0RE_0RF1LB_0LB1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17568_03 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RG_1LE0LE_0LF1RB_1RA1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LG_1RE0RE_0RF1LB_1LA1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17568_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_0LE0RF_0RA1LC_0LA0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_0RE0LF_0LA1RC_0RA0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17568_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RB0LF_1LC0LB_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1LB0RF_1RC0RB_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17568_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RB0LF_1LC1LA_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1LB0RF_1RC1RA_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17568_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1LB1RE_0RC0LF_1LC0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_1RB1LE_0LC0RF_1RC0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17568_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1RF1RB_1LG1LF_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1LF1LB_1RG1RF_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17568_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1RB0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1LB0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17568_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RA1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LA1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17568_11 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RF_0LE0RA_1RC1LC_0LF1LE_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LF_0RE0LA_1LC1RC_0RF1RE_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17568_12 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LC_1LE0LA_1LE0LF_1LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RC_1RE0RA_1RE0RF_1RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17568_13 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LD_1LE1RB_1LF1LA_1LC0LE_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RD_1RE1LB_1RF1RA_1RC0RE_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17568_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0LD_1RB0LE_1LF0RF_1LD1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RC0RD_1LB0RE_1RF0LF_1RD1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
