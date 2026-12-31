(* SBC7_17079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17079_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17079_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RF0LD_1LA---_1RB1LF_0LB0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LF0RD_1RA---_1LB1RF_0RB0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17079_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RF0LD_1LA---_1RB1LF_0LB0LG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LF0RD_1RA---_1LB1RF_0RB0RG_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17079_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RF0LD_1LA---_1RB1LF_0LG0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LF0RD_1RA---_1LB1RF_0RG0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17079_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_---1LD_1LE1RG_1RF0RC_1RA1RB_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17079_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_---1LD_1LE1RG_1RF0RC_1RA1RB_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_17079_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0RE1LD_1RA0LB_0LD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_17079_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0RE1LD_1RA0LB_1LG1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_17079_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0RE1LD_1RA0LB_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17079_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17079_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LE0LG_0LB0LD_1RB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RE0RG_0RB0RD_1LB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17079_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17079_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17079_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LA1LD_0LE0RE_0LB1RB_1RG0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RA1RD_0RE0LE_0RB1LB_1LG0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17079_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_1RA1RC_---0LF_0LA0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
