(* SBC7_20110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20110_00 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RD0LB_1LC0RE_1RF0LD_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20110_01 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD0LB_1LE0RE_0LF1LG_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_02 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_0RB0LF_1LD---_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_0LB0RF_1RD---_1LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_03 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD0LF_1LD---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD0RF_1RD---_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_04 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD0LF_1LD---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD0RF_1RD---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_05 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD0LF_1LD---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD0RF_1RD---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_06 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD0LF_1LD---_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD0RF_1RD---_1LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20110_07 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD0LF_1LD---_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD0RF_1RD---_1LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20110_08 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LD0LC_1RE1LG_0RA0RA_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_0RD0RC_1LE1RG_0LA0LA_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20110_09 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LD0LC_1RE1LG_0RA0RE_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_0RD0RC_1LE1RG_0LA0LE_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20110_10 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LD0LC_1RE1LG_0RA0RG_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_0RD0RC_1LE1RG_0LA0LG_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20110_11 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RF0LD_1LE1LB_0RA1LB_0RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_0LF0RD_1RE1RB_0LA1RB_0LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20110_12 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LD0LB_1LE0RF_1RA1LB_1RD1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RD0RB_1RE0LF_1LA1RB_1LD1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20110_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0RD_1RF0RB_0LD0RB_1RF1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20110_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0RD_1RF0RB_0LD0RB_1RF1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
