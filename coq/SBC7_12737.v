(* SBC7_12737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12737_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1RF0RB_1LB0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1LF0LB_1RB0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12737_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1RE1LD_1RF1LB_1RA1RG_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12737_02 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RC_0RF0RE_1LC1LB_1LD0RG_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_04 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LE_0LA0RC_0LF0RE_0RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RE_0RA0LC_0RF0LE_0LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_05 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LE_0LA0RC_0LF0RE_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RE_0RA0LC_0RF0LE_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12737_06 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LF_1RD0RA_1LB0LG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12737_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE1RF_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE1LF_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12737_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LG_0RE0RC_1RF1RA_0LC0LB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_09 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RE_1RE0LD_1LC1LF_0LC0RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0LD_1LF1RA_0LC0RG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0LG_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0RB_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12737_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE1RA_1LF1LG_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12737_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RF_1LE0RC_1LG0LF_1LE0RD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
