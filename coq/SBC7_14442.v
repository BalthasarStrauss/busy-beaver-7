(* SBC7_14442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14442_00 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE1LG_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14442_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14442_02 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14442_03 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0LB0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14442_04 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1RE1RG_0LC---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14442_05 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1LF_0LF1LE_---1RB_0LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1RF_0RF1RE_---1LB_0RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14442_06 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1LF_0LF1LE_---1RB_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1RF_0RF1RE_---1LB_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14442_07 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1LF_0LF1LE_---1RB_0LA0RF_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1RF_0RF1RE_---1LB_0RA0LF_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14442_08 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RD_0LA0RE_1LA1LF_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LD_0RA0LE_1RA1RF_0RF1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14442_09 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14442_10 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14442_11 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_---0LE_0RA1LF_0LA1LB_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LF_---0RE_0LA1RF_0RA1RB_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14442_12 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_0RE1LE_0LA0LB_0LF0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LF_0LE1RE_0RA0RB_0RF0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14442_13 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_1LE1LE_0LA0LB_0LF0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LF_1RE1RE_0RA0RB_0RF0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14442_14 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.
