(* SBC7_20057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20057_00 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LE0LD_1LC1RB_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20057_01 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LE0LD_1LC1RD_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20057_02 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LE1LD_0RD0LB_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20057_03 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB0LA_---0LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB0RA_---0RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20057_04 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB0LA_---0LA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB0RA_---0RA_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_05 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB0LA_---0LA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB0RA_---0RA_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_06 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB0LA_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB0RA_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20057_07 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB0LA_---1RG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB0RA_---1LG_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_08 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB1LC_---0LA_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB1RC_---0RA_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_09 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB1LC_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB1RC_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20057_10 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB1RC_---0LA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB1LC_---0RA_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_11 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB1RC_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB1LC_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_12 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF0LD_1LA0LG_0RB1RG_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RF0RD_1RA0RG_0LB1LG_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20057_13 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RA0LD_1LE---_1LF0LG_1LG0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LA0RD_1RE---_1RF0RG_1RG0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20057_14 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD0LC_1RB1LF_0RD0RD_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD0RC_1LB1RF_0LD0LD_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
