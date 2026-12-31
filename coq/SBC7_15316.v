(* SBC7_15316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15316_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_1RE1LB_1RA1LG_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15316_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RF0LD_1LE---_0RA0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1LF0RD_1RE---_0LA0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15316_02 : ~halts (TM_from_str "1RB1LA_1LC1RG_---0LD_0LE0RA_1LF0LE_0RA1LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_---0RD_0RE0LA_1RF0RE_0LA1RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15316_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_---0LD_0LE0RF_1LF0LE_0RA1LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_---0RD_0RE0LF_1RF0RE_0LA1RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15316_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_---0LD_0RE0LE_1LF0LB_1RA1RG_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15316_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LD_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15316_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF1RD_1RF1RE_0RD---_1LA0LA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15316_07 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1LB_1LE0LC_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1RB_1RE0RC_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15316_08 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1LD_1LE0LC_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1RD_1RE0RC_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15316_09 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RE1LD_0LE0RG_0RB1LF_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LE1RD_0RE0LG_0LB1RF_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15316_10 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LA1LD_1LE1LC_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RA1RD_1RE1RC_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15316_11 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF0RD_0RF0RE_1RC1RD_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15316_12 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF0RD_0RF0RE_1RC1RD_1RA0LB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15316_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF1LD_0LE0RF_0RB1LC_0RA0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RF1RD_0RE0LF_0LB1RC_0LA0RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15316_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF1LD_0LE0RG_0RC1LF_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RF1RD_0RE0LG_0LC1RF_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
