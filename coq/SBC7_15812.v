(* SBC7_15812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15812_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD---_0LE0LC_1LA1RG_1RE1LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15812_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RA_0LE0LC_1LA1RC_1RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LF1RB_0RG---_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RF1LB_0LG---_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LF1RB_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RF1LB_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LG1RB_0RE---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RG1LB_0LE---_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LG1RB_0RE---_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RG1LB_0LE---_0LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15812_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LG1RB_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RG1LB_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE---_1LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15812_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LG1RB_0RF1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_1RG1LB_0LF1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
