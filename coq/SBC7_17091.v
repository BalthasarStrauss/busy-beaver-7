(* SBC7_17091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17091_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17091_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17091_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17091_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_0RA0LF_1RD0LD_0RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17091_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_1LE---_1RB0LG_1LA1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA0RD_1RE---_1LB0RG_1RA1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17091_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_1LE---_1RB0LG_1LA1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA0RD_1RE---_1LB0RG_1RA1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17091_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RE0LD_1LE---_1RB0LG_1LA1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LE0RD_1RE---_1LB0RG_1RA1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17091_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RE0LD_1LE---_1RB0LG_1LA1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LE0RD_1RE---_1LB0RG_1RA1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17091_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA0LD_1RC0LE_0LC0LF_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17091_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1RB_1LD---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17091_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1RB_1LD---_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17091_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1RB_1RF---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17091_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1RB_1RF---_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17091_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1RD_1RF---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17091_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
