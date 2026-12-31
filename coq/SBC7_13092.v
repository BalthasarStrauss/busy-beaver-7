(* SBC7_13092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RG0LB_1LE0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_1LC0LE_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_1LD0LB_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1RD_0RE0LD_1LB0RG_0RD0RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_04 : ~halts (TM_from_str "1RB---_1LC1LC_0LD0RC_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RD0LC_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_05 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD0RF_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD0LF_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LG0LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RG0RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_07 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RD_0RE0LD_1LC1RG_1RD1RA_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_08 : ~halts (TM_from_str "1RB---_1LC1LD_1LC0RB_0LE0RD_1RA1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RC0LB_0RE0LD_1LA1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_09 : ~halts (TM_from_str "1RB---_1LC1LD_1RD1LD_0RE0RF_0RG0LB_1RB0LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_10 : ~halts (TM_from_str "1RB---_1LC1LD_1RD1LD_0RE1RF_0RG0LB_0LG0RE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13092_11 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LD_0RE1RG_0RF0LB_0LG0RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_12 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LD_0RE1RG_0RF0LB_1LD0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13092_13 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LD_0RE1RE_0RG0LF_0RG1RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13092_14 : ~halts (TM_from_str "1RB---_1LC1LE_0LA0LD_1LE1RG_0LF0RE_1RA0LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RA0RD_1RE1LG_0RF0LE_1LA0RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
