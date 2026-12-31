(* SBC7_14787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14787_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_1RG1RD_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14787_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RG_1LB0LE_0RG0RF_0LC---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14787_02 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RG_1LB0LE_1RF0RF_0LC---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_03 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0LE_1LE---_0LF0RF_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0RE_1RE---_0RF0LF_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14787_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD---_0RF1LA_1RD1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_05 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD0RE_0RG1LB_1RA0RF_1LC---_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_06 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA0LE_0LB1LE_0LF0RG_1RB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA0RE_0RB1RE_0RF0LG_1LB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1LG_0LB1LE_0LF---_0RG1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1RG_0RB1RE_0RF---_0LG1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1LG_0LB1LE_0LF---_1RB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1RG_0RB1RE_0RF---_1LB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14787_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1LG_0LB1LE_0LF---_1RB1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1RG_0RB1RE_0RF---_1LB1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_14787_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RA_0LA1LE_0LG0LF_1LE1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD0LA_0RA1RE_0RG0RF_1RE1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_14787_11 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RC_1RG0LE_0RA1LF_1LC---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D C [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14787_12 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RE_1LG1LA_0RC1LF_1RC0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD0LE_1RG1RA_0LC1RF_1LC0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14787_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA1LD_1RE0LG_1LB1RC_1LD---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA1RD_1LE0RG_1RB1LC_1RD---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14787_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA1LD_1RE0LG_1LB1RC_1LD---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA1RD_1LE0RG_1RB1LC_1RD---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
