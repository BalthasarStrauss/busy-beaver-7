(* SBC7_14510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_00 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RB0LD_1LE---_1RF0LF_0LC0RA_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LB0RD_1RE---_1LF0RF_0RC0LA_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14510_01 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_02 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RB0LD_1LE---_1LF0LG_1LB0RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_1LB0RD_1RE---_1RF0RG_1RB0LA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RB0LD_1LE0RA_0RF0LF_0LC1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_1LB0RD_1RE0LA_0LF0RF_0RC1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_04 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RB0LD_1LE0RA_0RF0LF_0LC1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_1LB0RD_1RE0LA_0LF0RF_0RC1RB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1LA0LA_0LG0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1RA0RA_0RG0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14510_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LA1LE_---0LF_1LD0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RA1RE_---0RF_1RD0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB1LF_1LE1LB_---0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RB1RF_1RE1RB_---0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14510_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LE1LF_0LB1LA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RE1RF_0RB1RA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1LA1LE_0LG0LF_1LD0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1RA1RE_0RG0RF_1RD0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14510_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1RD1LE_---0LF_1LG0LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1LD1RE_---0RF_1RG0RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_11 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LA0LD_1LE0RB_1RA0LF_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LC_0RA0RD_1RE0LB_1LA0RF_0RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14510_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LA0LD_1LE0RB_1RB0LF_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LC_0RA0RD_1RE0LB_1LB0RF_0RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14510_13 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14510_14 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
