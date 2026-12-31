(* SBC7_12675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12675_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0LC1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12675_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12675_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RA_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12675_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12675_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12675_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RG0LB_1RC0LF_1RD1RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12675_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LC_1RB1LF_0LD1LG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0LB0RC_1LB1RF_0RD1RG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12675_07 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LD_1LE0RG_1LA1RG_0RC0LE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12675_08 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1RE0LE_0RB0LA_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12675_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_0LE0RF_1RF0LF_1RC0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12675_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RC1RE_0RB0LE_0RG0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12675_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1RC_0LF0LE_1LF0RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD1LC_0RF0RE_1RF0LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12675_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RC0LD_0RB1LE_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LC0RD_0LB1RE_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12675_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LC_1RA0LE_0RA0LC_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12675_14 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0LD_1LE0RF_0LC0LB_1RG0LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
