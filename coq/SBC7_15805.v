(* SBC7_15805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15805_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LD1RG_0LA1RE_0RF1LE_1LD1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_0LF0LA_0RE1RB_1LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_0RF0RA_0LE1LB_1RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_1LF0LA_0RE1RB_1LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_1RF0RA_0LE1LB_1RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_1LF0LA_0RE1RB_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_1RF0RA_0LE1LB_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_1LF0LA_0RE1RB_1LA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_1RF0RA_0LE1LB_1RA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_1LF0LA_0RE1RB_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_1RF0RA_0LE1LB_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15805_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RF_---0LE_1LF0LG_1LG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LF_---0RE_1RF0RG_1RG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15805_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LF0RE_1RC1RF_0LA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15805_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RE_0LF0RE_0LD1RF_0LA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15805_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1LF_1RG0LE_1LF1RB_1LD0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1RF_1LG0RE_1RF1LB_1RD0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_15805_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1RE_0LF0RC_0RD0RF_1LC1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15805_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LB---_1RE0RG_1LF0LE_1LA1LE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0RB---_1LE0LG_1RF0RE_1RA1RE_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15805_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LB1LB_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0RB1RB_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0LE_0LF0LA_0RE1RB_0LG---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0RE_0RF0RA_0LE1LB_0RG---_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15805_14 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0LE_1RF0LA_0RE1RB_0LC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0RE_1LF0RA_0LE1LB_0RC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
