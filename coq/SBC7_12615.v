(* SBC7_12615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12615_00 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RB_1LE1RA_0LF1RG_0LA0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12615_01 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RE_0LE1RA_1RF1LD_0RC1LF_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12615_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LE_1RC1RA_0LD1LB_0RC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12615_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12615_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_1RE1RA_1LC0RF_0LD---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12615_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LF_0LE1RA_0RA1LB_1LC1RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12615_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD0LD_1LE1RF_1RA0LF_1LB1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_12615_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RG_0LE1RA_1LA1LD_0RC---_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12615_08 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12615_09 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD1RE_0LE---_1RF0LB_0RC1RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12615_10 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12615_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA---_0RE0RA_0LF0LF_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12615_12 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12615_13 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0RA_1LE---_1LF0RF_1RC0LC_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0LA_1RE---_1RF0LF_1LC0RC_0LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12615_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0RD_1RC1LD_0RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RE0LD_1LC1RD_0LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
