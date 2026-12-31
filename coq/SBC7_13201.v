(* SBC7_13201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LF_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13201_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1RE0LA_0LG0LF_0LC1LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1LE0RA_0RG0RF_0RC1RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13201_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1RE1RB_1LG0LF_0LC1LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1LE1LB_1RG0RF_0RC1RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13201_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1RC0LE_1LC1RG_1RE0RF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LB_0RG0LA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13201_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE1LD_1RB1LB_1RG0LB_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE1RD_1LB0LC_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_0LF0LD_0RG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_1LC0LF_0RG0LF_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13201_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1RE1RB_1LC1LB_0RG0LF_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13201_10 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1LE1LF_0LB0LD_0RA0RE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RF1RD_1RE1RF_0RB0RD_0LA0LE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13201_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_0LE0RF_1RF0LF_0RA1RD_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13201_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE0RG_1LF0LG_1LA0LC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE0LG_1RF0RG_1RA0RC_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13201_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_0LB1LE_1RF1RA_0LE0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13201_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_1LE1LF_0RD0LD_0LB0RE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_1RE1RF_0LD0RD_0RB0LE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
