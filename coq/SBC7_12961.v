(* SBC7_12961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12961_00 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1LE1RG_1RF1RG_0LD0RA_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12961_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0LD_0LE1LC_1RF0LG_1RA0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RE0RD_0RE1RC_1LF0RG_1LA0LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12961_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0LC1RC_1RG0RF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12961_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0LC1RC_1RG0RF_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_12961_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1RE0LF_0LD0LG_1RC1LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12961_05 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0RD_1RG0LC_1RF1LA_0LC1LD_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RE0LD_1LG0RC_1LF1RA_0RC1RD_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12961_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RC1RD_1LF0RE_0RB1LA_1RE0LG_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12961_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RA0LD_0RE1LG_0LC0RA_1RD0RF_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12961_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_0RE0LG_1RF0RA_1RB0RG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RD_0LE0RG_1LF0LA_1LB0LG_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12961_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_0RE1LE_0RG0LF_0RG1RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12961_10 : ~halts (TM_from_str "1RB---_1LC0LG_0LG0LD_1RE1LC_1RF0LB_0LF1RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12961_11 : ~halts (TM_from_str "1RB---_1LC0LG_0LG0LD_1RE1LC_1RF0LB_1RB1RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12961_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1LG0LE_0RF1RG_1RC1LA_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RF0LD_1RG0RE_0LF1LG_1LC1RA_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12961_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RB1LD_1LE0LC_1LF0RB_1RE1LA_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB1RD_1RE0RC_1RF0LB_1LE1RA_0LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12961_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RD0RE_1RF0LG_0RG0RF_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
