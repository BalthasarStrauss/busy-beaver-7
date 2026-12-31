(* SBC7_16450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16450_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RE---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LE---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16450_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LG---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_16450_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LA1LD_1LE0LC_1LF1LF_0RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RA1RD_1RE0RC_1RF1RF_0LG---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16450_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0RD_1RG1RE_0LA---_0LG1LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0LD_1LG1LE_0RA---_0RG1RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16450_04 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE0RD_0RA0LB_1RF1LC_0RB---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16450_05 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16450_06 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LG0LD_0RE1LB_1RA0LC_---0RE_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RG0RD_0LE1RB_1LA0RC_---0LE_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16450_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LG0RD_0RB1RE_0LA---_0LG0RC_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16450_08 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LG0RD_0RB1RE_0LA---_0RG0RC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16450_09 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0RD_0RB1RE_0LA---_0LG0RC_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16450_10 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD0LB_1RE1RD_1LF1RC_---0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16450_11 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_1RE0RA_0RF0RB_0LB---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_1LE0LA_0LF0LB_0RB---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16450_12 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RA0LD_1LE1RE_0RA1LG_0LC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LA0RD_1RE1LE_0LA1RG_0RC---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16450_13 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_0LA0LC_0RF0RG_1LC1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_0RA0RC_0LF0LG_1RC1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16450_14 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_1LE0RD_0LA0RE_0LG0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_1RE0LD_0RA0LE_0RG0RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
