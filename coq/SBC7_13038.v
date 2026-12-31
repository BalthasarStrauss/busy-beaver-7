(* SBC7_13038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13038_00 : ~halts (TM_from_str "1RB---_1RC---_1RD1RF_1LE0RC_1LG0LF_1LE0RD_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13038_01 : ~halts (TM_from_str "1RB---_1RC0LA_0RD1LG_1LD1LE_0LG0LF_1LE0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_0LD1RG_1RD1RE_0RG0RF_1RE0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13038_02 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RG_0RA0LE_0LA1LF_1LB0RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_0RD0LG_0LA0RE_0RA1RF_1RB0LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13038_03 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RG_1RE0LF_1RF1RA_1LD1LC_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13038_04 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1RG0LE_0RA0LF_1LG0LD_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13038_05 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RF_0LE0RG_1LF0LG_1RD1LG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_13038_06 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1LG_0RE0LB_1LF1RA_1LG1LA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E C [1] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_13038_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RG0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LG0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13038_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1RF0RE_1LB0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1LF0LE_1RB0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13038_09 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_0LE0RE_1LB1RE_0RC1RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0101 d1a=01 *)
Lemma sbc7_13038_10 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RG_1LE0RB_1RF0LE_1LD0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13038_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1LD_1LG1LA_1RA0RF_0RB0LD_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RC1RD_1RG1RA_1LA0LF_0LB0RD_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13038_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LF_1LB0LG_1RF0LC_1RD0RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13038_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_1LD1LE_0LF1LC_0LA0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LB_1RD1RE_0RF1RC_0RA0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13038_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE1RC_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
