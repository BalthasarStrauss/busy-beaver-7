(* SBC7_13066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13066_00 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0LG1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_01 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE0LF_1LC1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_02 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_1RE1RB_1LB1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE0LA_1LC1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_04 : ~halts (TM_from_str "1RB---_0LC0RF_1RF1RD_1LE1RG_0LC1RF_0RD0LF_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_05 : ~halts (TM_from_str "1RB---_0LC0RG_0LE0RD_1LE0LB_0RF1LG_1LA0RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RE0LD_1RE0RB_0LF1RG_1RA0LF_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13066_06 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_07 : ~halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1LE1RC_1RF0LD_1LC0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13066_08 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LG_0LA1LF_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RG_0RA1RF_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_09 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13066_10 : ~halts (TM_from_str "1RB---_0LC0RG_1RG0LD_0LE0LA_1LF1LF_1LB0RB_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG0RD_0RE0RA_1RF1RF_1RB0LB_0LF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13066_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RG0LD_1LE1RF_0LF---_0RB0LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_13066_12 : ~halts (TM_from_str "1RB---_0LC1LB_0RE0LD_1RA1LB_1RF1RE_0RG0RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13066_13 : ~halts (TM_from_str "1RB---_0LC1LB_0RE1LD_1RE0LF_0LA0RF_1RG0RA_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13066_14 : ~halts (TM_from_str "1RB---_0LC1LC_0LF1LD_1RE0RB_1LG1RC_0LG0RD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RF1RD_1LE0LB_1RG1LC_0RG0LD_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
