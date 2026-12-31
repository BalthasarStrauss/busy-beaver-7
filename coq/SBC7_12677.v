(* SBC7_12677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12677_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12677_01 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB1LC_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12677_02 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RD_0RA0LE_1LG0LF_0LE0LD_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12677_03 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RC0LE_1LG1LA_0RB0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1LC0RE_1RG1RA_0LB0RG_1RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12677_04 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RA_1LE0RG_1RD0LF_1LD0LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LA_1RE0LG_1LD0RF_1RD0RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12677_05 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RF_1RD1LE_1RC0LF_1LG0RB_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LF_1LD1RE_1LC0RF_1RG0LB_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_12677_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RG1RF_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LG1LF_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D B [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12677_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LA_0LF0RE_0RG1LC_1RA0LC_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RA_0RF0LE_0LG1RC_1LA0RC_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12677_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LG_0LF1RE_0RC0LB_0RG1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RG_0RF1LE_0LC0RB_0LG1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12677_09 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RC_0RF0RE_1LC1LB_0RG0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12677_10 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LG_1LE1RC_0LF0RG_0RA1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RG_1RE1LC_0RF0LG_0LA1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12677_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RF0LE_1LD1RC_1RA0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12677_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RG1RA_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12677_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_0LE0LB_1RF1LG_1LE0RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LE_0RE0RB_1LF1RG_1RE0LA_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12677_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LF_1RD0RA_1LB0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
