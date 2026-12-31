(* SBC7_16600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1RD0LF_0LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1LD0RF_0RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1RD0LF_0LC0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1LD0RF_0RC0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16600_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0LG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0RG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16600_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_0RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_0LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16600_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LB1LE_1LF0LF_1RG0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RB1RE_1RF0RF_1LG0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_---0RA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RB_0LD0RG_---0LA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LB_1LC0LG_---0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RB_1RC0RG_---0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LB_1LF0LG_1RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RB_1RF0RG_1LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16600_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LB_1RA0LF_0LC1LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RB_1LA0RF_0RC1RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16600_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LD1LD_0RA1LE_---0LF_0LB0LG_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0RD1RD_0LA1RE_---0RF_0RB0RG_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16600_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LE0LD_1LC1LG_0RF---_1RA0RC_1RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16600_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF0RC_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF0LC_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16600_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA---_0RG1LF_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16600_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA0LG_0LE1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16600_14 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LG_0RF1RB_1RB0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
