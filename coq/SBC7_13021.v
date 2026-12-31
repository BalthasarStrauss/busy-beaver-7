(* SBC7_13021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13021_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RB1LD_0LE0RF_0LB0LF_1RG0LC_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1LB1RD_0RE0LF_0RB0RF_1LG0RC_1LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LB0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13021_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LD0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LD0RA_0RG---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13021_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RE1RF_0LB0RA_0RG0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13021_05 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_0RE1RG_0RF0LB_1LD0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_0RE1RG_0RF0LE_0LB0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13021_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_0RE1RG_0RF0LE_0LB0RA_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13021_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1RB_1LE0RE_1RC0LG_1LF1LB_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1LF1LB_1RE0LE_1LC0RG_1RF1RB_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LA0RD_1LE0RD_1LF1LG_0RG1RB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RA0LD_1RE0LD_1RF1RG_0LG1LB_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13021_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0LC0RD_1RG0RF_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13021_11 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB1LG_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB1RG_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_12 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LC_1LE1RG_1LF0RC_1RB1RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_13021_13 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0RC1LG_1LF1RD_0LA0LB_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE0RD_0LC1RG_1RF1LD_0RA0RB_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13021_14 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_0RE0LD_1LC1RG_1RB1RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
