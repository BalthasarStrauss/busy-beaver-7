(* SBC7_13074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RG0RG_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RG0RG_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RG0RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RG0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RG_1RG0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13074_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC0LE_1RG0RA_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13074_07 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE0LD_1RG0LF_0LB0RE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RA_1RE0RD_1LG0RF_0RB0LE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_0LE0LB_1LF1RE_1RC0LE_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1LE0LB_1RC0LF_1LE1RF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13074_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LB_0LE1RA_1RD0LF_1LE1RF_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13074_11 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LD_1LE0RF_1LB0LF_1RA1RD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13074_12 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LD_1LE1RA_0LD0LF_1RE1RD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13074_13 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LD_1LE1RA_1LB0LF_1RA1RD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_13074_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF0LC_0RB1LC_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF0RC_0LB1RC_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
