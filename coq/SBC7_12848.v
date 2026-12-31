(* SBC7_12848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE1LE_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_1LG0RA_0RE0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12848_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LB1RB_1RB0RE_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_0RB1LB_1LB0LE_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12848_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0LE1RE_0RF1RF_0RG0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0LE1RE_0RF1RF_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LD_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LF_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF0LF_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_1LD0LF_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_0LD0LF_0RG0LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RB_1LC0LF_0RG0LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1RB_0RB1RC_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12848_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1RB_0RB1RC_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LG_0LE0LA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RG_0RE0RA_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12848_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LG_0LE0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RG_0RE0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
