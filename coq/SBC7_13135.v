(* SBC7_13135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RG0RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1LG0RG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RG0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1LG0RG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RG0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RG_1RE0RG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_0LG1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RB0RG_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RB1RG_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RG0RG_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RB0RG_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13135_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_0RF1LC_1LD1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_13135_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LC_0LE0LD_1LF0LD_0LG1LB_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RC_0RE0RD_1RF0RD_0RG1RB_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13135_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RA_0RE0LB_1LF1RE_1RC0LE_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
