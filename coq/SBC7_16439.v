(* SBC7_16439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16439_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_1LE---_1RA0LB_0LD1RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_1RE---_1LA0RB_0RD1LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LG0LD_1RE---_1LA0LA_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RG0RD_1LE---_1RA0RA_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LG0LD_1RE---_1LA0LA_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RG0RD_1LE---_1RA0RA_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RB0LD_1RE---_1LA0LA_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LB0RD_1LE---_1RA0RA_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RB0LD_1RE---_1LA0LA_0LB0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LB0RD_1LE---_1RA0RA_0RB0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RB0LD_1RE---_1LA0LA_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LB0RD_1LE---_1RA0RA_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16439_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RC0RD_1RF1RE_0RB0LA_1LE---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16439_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RC0RD_1RF1RE_0RB0LA_1LE---_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16439_08 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0LD_0LB1RB_---1RF_1RA0RC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16439_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0LD_1LC---_0RA1LE_1RG1LA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16439_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RG0LD_1RE---_1LA0LA_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LG0RD_1LE---_1RA0RA_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16439_11 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RE_0RA1LG_1RD---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE0RD_0RC0LE_0LA1RG_1LD---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16439_12 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RE_0RA1LG_1RD---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE0RD_0RC0LE_0LA1RG_1LD---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16439_13 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RE_0RA1LG_1RD---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE0RD_0RC0LE_0LA1RG_1LD---_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16439_14 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RE_0RA1LG_1RD---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE0RD_0RC0LE_0LA1RG_1LD---_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
