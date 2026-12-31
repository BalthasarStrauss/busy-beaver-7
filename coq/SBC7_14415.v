(* SBC7_14415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_00 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RB0LD_1RC1LF_0LD0RE_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LB0RD_1LC1RF_0RD0LE_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_01 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RB0RD_0LA1LE_0LF0RE_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LB0LD_0RA1RE_0RF0LE_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_02 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_0RB1LF_0RF0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE0RD_0LB1RF_0LF0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14415_03 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_0RE1RF_1LF0RD_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_04 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_1RA1LF_0LD0RE_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE0RD_1LA1RF_0RD0LE_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_05 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_1RA1LF_1RB0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE0RD_1LA1RF_1LB0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_06 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_1RE1LF_0RF0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE0RD_1LE1RF_0LF0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_07 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE0LD_1RE1LF_1RB0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE0RD_1LE1RF_1LB0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14415_08 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RE1LD_1RE1LB_0RG0LF_---0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LE1RD_1LE1RB_0LG0RF_---0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_09 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1LA---_0LB0RE_0LF0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1RA---_0RB0LE_0RF0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_10 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1LA---_0LB0RE_0LF0RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1RA---_0RB0LE_0RF0LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_11 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1RA1LF_0LD0RE_0LA1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1LA1RF_0RD0LE_0RA1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14415_12 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1RA1LF_1LC0RE_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1LA1RF_1RC0LE_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14415_13 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14415_14 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF1LD_1LA0RE_0LC0RB_0RD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF1RD_1RA0LE_0RC0LB_0LD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
