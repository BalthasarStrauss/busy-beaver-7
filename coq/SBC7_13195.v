(* SBC7_13195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_13195_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_0RD0LF_1RA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_0LD0RF_1LA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13195_01 : ~halts (TM_from_str "1RB---_1LC0LC_0RG1LD_0LE0LB_1LF0RG_1RC0LA_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LG1RD_0RE0RB_1RF0LG_1LC0RA_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13195_02 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_03 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0LD_1RE1RG_0LF0RA_1LD0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13195_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RA1LE_1LB0RF_1LE0RG_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13195_05 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_0RE1RG_0RF0LB_1LD0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_06 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LC_0LE0RA_1LF1RG_1RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0RF0RA_0RC0LE_0RG0LF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_08 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LD_1RE0LE_1RB1LF_0RB0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_09 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LD_0RE0LB_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13195_10 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_1LE1LA_1LF1LB_1LC1RC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG0RD_1RE1RA_1RF1RB_1RC1LC_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_1RD0RC_0RF0LG_0LE1RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_1LD0LC_0LF0RG_0RE1LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_0RE0LG_0LF0RA_1RA0RC_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13195_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0RE1RF_1LF0RA_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13195_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1LB1RE_1LF1RB_0RC0LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1RB1LE_1RF1LB_0LC0RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
