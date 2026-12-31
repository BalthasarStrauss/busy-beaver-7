(* SBC7_20007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20007_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LF_0RD0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RF_0LD0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20007_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LG_0LB0LF_0LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RG_0RB0RF_0RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20007_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LG_0LC0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RG_0RC0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20007_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_1LE1LG_1RB0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_1RE1RG_1LB0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20007_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LE1LF_0LB0LD_0LG0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_1RE1RF_0RB0RD_0RG0RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0LG0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0RG0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0LG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0RG0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0LG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0RG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_1LG0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_1RG0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_1RG0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_1LG0RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_1RG0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_1LG0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LG0LF_---0LD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RG0RF_---0RD_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20007_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LG0LF_---0LD_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RG0RF_---0RD_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
