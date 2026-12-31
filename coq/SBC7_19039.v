(* SBC7_19039.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19039) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19039_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_0LE0LD_0RF1RB_1LA0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19039_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_1LE0LB_1RF0LB_1LC1RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19039_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_1LE1LF_1RF0LB_0RG1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19039_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_1LE1LF_1RF1LF_0RG1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19039_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE0LD_1LB1LG_1RC0RF_1RA---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE0RD_1RB1RG_1LC0LF_1LA---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19039_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF0RD_---0LE_0RB1LC_1LA0LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LG---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_0RG---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_0LG---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_1RE---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_1LE---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19039_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1LE1LA_0LB0LD_1RE---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RF1RD_1RE1RA_0RB0RD_1LE---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19039_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1RD_---1LA_0RB1LC_1LA0LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19039_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LC_0LB0LE_0RF---_1LA0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19039_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LC_0LB0LE_0RF---_1LA0RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
