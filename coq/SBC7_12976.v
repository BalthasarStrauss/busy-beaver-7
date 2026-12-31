(* SBC7_12976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LE_1LE1RF_0LB0RC_1LF1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_01 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RF_1LE1RG_0LB0RA_0LB0RC_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12976_02 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LB1LE_1RD0RB_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101111 d1a=1 *)
Lemma sbc7_12976_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1RG0LE_1LF1LG_0RB0LA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;1;1] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12976_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RD_0RE1LE_0LA0LF_1LG0RD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12976_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0RB0LE_0LF1RC_1RA1LA_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12976_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LG_0LF1RE_0RC0LB_1RB1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RG_0RF1LE_0LC0RB_1LB1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_07 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1LA_0RG0LE_0LF0RF_1RD1LC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD1RA_0LG0RE_0RF0LF_1LD1RC_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RF0LE_1LD1RE_1RA0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12976_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE0LF_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE0RF_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_0RF0LE_1LF0RB_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_0LF0RE_1RF0LB_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12976_11 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0RB0LE_1LB0RF_0LD0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_0LB0RE_1RB0LF_0RD0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12976_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LA_0LE1LD_1RA0LC_0RG0RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RA_0RE1RD_1LA0RC_0LG0LF_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12976_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RC_0RE1LB_1LF0RA_1RD0LG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12976_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LC0LD_1LF1LE_0LB1RG_1LA1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RC0RD_1RF1RE_0RB1LG_1RA1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
