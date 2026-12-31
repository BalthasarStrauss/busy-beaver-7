(* SBC7_13101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_13101_00 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_0LF1LB_0LC1RE_0RF1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_0RF1RB_0RC1LE_0LF1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13101_01 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RD_1RG1LE_0LG1LA_1LC1LD_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0LD_1LG1RE_0RG1RA_1RC1RD_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13101_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LD_1LE1RG_0RB1LA_0LB0RC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13101_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB0RE_1RF1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB0LE_1LF1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13101_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LG_0LB1LA_0LC0RG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RG_0RB1RA_0RC0LG_0LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13101_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RG_0LB---_0LC0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LG_0RB---_0RC0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13101_06 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0LE1LD_0LF0LC_1LA0RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0RE1RD_0RF0RC_1RA0LG_1LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13101_07 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RB_1LA1LE_1LG1LF_0LC0RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LB_1RA1RE_1RG1RF_0RC0LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13101_08 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RA_0LA1LE_0LC0RF_0RG0LC_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13101_09 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RF_1LE1RD_1RB1LC_0RG0LC_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13101_10 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0LF0LE_1LD0LE_1RF0RC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13101_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF1LE_0RC0LD_1LA0RA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF1RE_0LC0RD_1RA0LA_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13101_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LD0LF_0LE1LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_13101_13 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0RF_1RF1LE_0RG0LC_0RA0LF_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13101_14 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RA1LC_0RB0RF_0LC0RG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
