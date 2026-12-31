(* SBC7_15809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LG0RF_0LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RG0LF_0RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LG0RF_0LA1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RG0LF_0RA1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15809_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LG1RF_1RC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RG1LF_1LC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0LG1RB_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0RG1LB_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15809_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15809_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_0LG0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_0RG0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15809_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
