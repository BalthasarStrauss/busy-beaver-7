(* SBC7_12672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_00 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RD_0RG0LE_1LB0LC_1RG1LA_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF0LD_0LG0RE_1RB0RC_1LG1RA_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_01 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RD_1RE0LD_0RB0LC_1RB1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF0LD_1LE0RD_0LB0RC_1LB1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12672_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1RD_1LA0RE_0RB1RB_0LG0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF1LD_1RA0LE_0LB1LB_0RG0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_03 : ~halts (TM_from_str "1RB---_1LC1LD_0RB0LD_1RE1RF_1LF0RA_0RG0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_04 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12672_05 : ~halts (TM_from_str "1RB---_1LC1LD_0RG0LD_1LE1RC_1RF0LD_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_06 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RB_0LE0RD_1RA1LF_0LG1LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LB_0RE0LD_1LA1RF_0RG1RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LB0RA_0RG0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_12672_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RF0LD_1RE1LE_0RF0LB_1LD1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12672_09 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LD_0RE0RG_0RF0LB_0LB0RA_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12672_10 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LD_0RE1RG_0RF0LE_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12672_11 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LD_0RE1RE_0RG0LF_0LD1RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12672_12 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LD_0RE1RE_0RG0LF_1LC1RD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12672_13 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1RD_0LG0RE_1LF0RF_0LB0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LG1LD_0RG0LE_1RF0LF_0RB0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12672_14 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1RG_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1LG_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
