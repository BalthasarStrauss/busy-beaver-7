(* SBC7_12687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12687_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB1LF_0RD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB1RF_0LD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RA0LD_1RE0RB_0RF1LD_1RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LE0RD_1RF0LE_1LA0LE_1RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12687_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA0LD_0RE0RB_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_04 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1RE0RG_0RF1LB_0LA1RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_05 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1RE1RF_0RF1LG_0LA1RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12687_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LB1RD_0RF1LE_---0LF_1LA0LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RB1LD_0LF1RE_---0RF_1RA0RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12687_07 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LC1RD_0RF1LE_---0LF_1LA0LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RC1LD_0LF1RE_---0RF_1RA0RD_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA0LD_1RE0RB_0RF1LE_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_09 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_1RB1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_10 : ~halts (TM_from_str "1RB0LA_1LC1LE_0LF0LD_0RE---_0RC0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_0RF0RD_0LE---_0LC0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_11 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RA0LD_0RE0LA_0LC0RF_1RB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_12 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE1RF_0RB0LF_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_13 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LA0RB_---0RF_1RG0RD_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12687_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LD0RB_0RG0RF_1LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
