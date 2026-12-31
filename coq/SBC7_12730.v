(* SBC7_12730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LF_0LC0LE_1LA1RE_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RF_0RC0RE_1RA1LE_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12730_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LB0LD_1LE0LF_0RD0LA_1RC1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RB0RD_1RE0RF_0LD0RA_1LC1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12730_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE1LF_1LD1LG_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_1LE1RF_1RD1RG_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RD_1RF1RE_0RB0LE_1RA0RD_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12730_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RC_1LF1LF_1LG1LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0RE0LC_1RF1RF_1RG1RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12730_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RF_1RF0RC_0RA0LF_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RB0LD_1RF1RD_0RA0RE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12730_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB0RE_0LF0RD_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB0LE_0RF0LD_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12730_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12730_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RC0RD_1RB1LE_1LF0RA_0RG1RB_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RF_1LC0RD_1RB1LE_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_---0LB_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12730_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LD_0LB0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12730_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LD_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12730_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RF0LB_1LD0RA_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
