(* SBC7_16409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16409_00 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1RB_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1LB_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16409_01 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1RF_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1LF_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16409_02 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE0LD_1LA0RE_0RB0RA_0LG---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1LE0RD_1RA0LE_0LB0LA_0RG---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16409_03 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RC1RD_1LE0RD_0LF1RA_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_0LC1LD_1RE0LD_0RF1LA_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16409_04 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RF0LD_1RA0LA_1RC0RE_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16409_05 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LD1LD_1RE0LG_---1RA_0RC0RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1RD1RD_1LE0RG_---1LA_0LC0LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16409_06 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LG1LD_1RE0LC_1LD1RA_1RE0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1RG1RD_1LE0RC_1RD1LA_1LE0LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16409_07 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RA0LD_1LE---_1RB0LG_0LG1RC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_0LA0RD_1RE---_1LB0RG_0RG1LC_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16409_08 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RA0LD_1LE---_1RE0RA_0LG1RC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_0LA0RD_1RE---_1LE0LA_0RG1LC_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16409_09 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RA0LD_1RE0LE_1RB0LA_---0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16409_10 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RA0LD_1RE0LE_1RB0LE_---0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16409_11 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD0LD_1RE0LA_1RB0RG_0RD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16409_12 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_0RF1RE_1LD1LB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_0LF1LE_1RD1RB_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16409_13 : ~halts (TM_from_str "1RB1LF_1LC0LG_0RA0LD_1LE---_1RF0LG_0LF0RA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0LA0RD_1RE---_1LF0RG_0RF0LA_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16409_14 : ~halts (TM_from_str "1RB1LF_1LC0LG_0RA0LD_1RE---_0LA0RA_1RE0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0LA0RD_1LE---_0RA0LA_1LE0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
