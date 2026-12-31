(* SBC7_12796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12796_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0RF0LB_1RD1RB_1LC1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12796_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LF0RD_0RE0LE_1LC1RG_1RD1RB_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12796_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_0RG1LF_0LG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_0LG1RF_0RG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12796_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0RB1LE_1RG0LC_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0LB1RE_1LG0RC_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12796_04 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_0RA1RE_1RF0LG_0RC0RE_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12796_05 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_0RA1RE_1RF0RG_0RC0RE_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_12796_06 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1RC_1RE1RF_0LF0RA_1LG1LG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12796_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE1LC_1RF0LG_0LG0RA_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12796_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RF1LD_0LE1LG_1LA1LD_1RB0LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LF1RD_0RE1RG_1RA1RD_1LB0RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12796_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1RA1LG_0RF0LB_0RD0RC_1LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_12796_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_0RG1RE_1RF0LF_0RB0LC_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12796_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0RB_0RE0RG_0RB1RA_1LD1RF_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12796_12 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1RE0LF_0RB0RG_1RB0LG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12796_13 : ~halts (TM_from_str "1RB---_1LC1RD_0RF0LD_0RE1LE_0LF0RG_1RG0LA_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12796_14 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0RD_0LE1LA_1RG1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RD0LD_0RE1RA_1LG1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
