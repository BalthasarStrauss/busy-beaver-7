(* SBC7_16469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16469_00 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LC1LD_1RA0LE_0LB0RD_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_0RC1RD_1LA0RE_0RB0LD_1RE1LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16469_01 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LB_1LE1RA_1LF0RG_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16469_02 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LB_1LE1RA_1LF1RA_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_03 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LC_1LE1RG_0LB0RC_1LB0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_04 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LD_1LE1RG_0LB0RC_0LD0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16469_05 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RD_1LA0LE_0LA1LF_1LD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LD_1RA0RE_0RA1RF_1RD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16469_06 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RD_1LA0LE_0LA1RE_1LD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LD_1RA0RE_0RA1LE_1RD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16469_07 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD0LE_1LC---_1RF1LC_1LG1RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_0RE1LE_1LA0RF_0RG0LG_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_1RA1LE_1RF1LE_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_1RA1LE_1RF1LE_0LD0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_1RE1LD_1RB0RA_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16469_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_1RE1LD_1RB0RA_0LD0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16469_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LC_0LE0RG_1LA0RC_0RC1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16469_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LE_0LE0RG_1LA0RC_0RC1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
