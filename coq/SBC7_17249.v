(* SBC7_17249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_17249_00 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_0LF0LF_0RA---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_0RF0RF_0LA---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17249_01 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_0LF0RA_0RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_0RF0LA_0LA---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17249_02 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_0LF1RB_0RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_0RF1LB_0LA---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17249_03 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF0RA_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF0LA_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_17249_04 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1LF_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1RF_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17249_05 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_1LF1RB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_1RF1LB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17249_06 : ~halts (TM_from_str "1RB1RG_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17249_07 : ~halts (TM_from_str "1RB1RG_0LC1LG_1RF0LD_0RE1LA_1LB1RC_0RE0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17249_08 : ~halts (TM_from_str "1RB1RG_0LC1LG_1RG1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1LG1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17249_09 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB0RF_0RF0RD_1LA1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17249_10 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB0RF_0RF0RD_1LE1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17249_11 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_0RF0RD_1LA1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17249_12 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_0RF0RD_1LE1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17249_13 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_1RF0RD_1LD1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17249_14 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_1RF0RD_1RA1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
