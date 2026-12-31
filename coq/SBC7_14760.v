(* SBC7_14760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14760_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0RA_1RE0LF_1LB0RG_1LE---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A E [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14760_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_---0LD_0LE1RF_1RF1LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---0RD_0RE1LF_1LF1RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_02 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1LA_0LF0RB_1RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1RA_0RF0LB_1LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_03 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1LA_0LF0RB_1RB1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1RA_0RF0LB_1LB1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_04 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1LF_0LF0RB_1RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1RF_0RF0LB_1LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_05 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1LF_0LF0RB_1RB1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1RF_0RF0LB_1LB1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14760_06 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LA1RD_1LE1RD_0LB1LF_1LE0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RA1LD_1RE1LD_0RB1RF_1RE0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14760_07 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RG0LD_0LE1LF_1RF1LG_0RA---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0LG0RD_0RE1RF_1LF1RG_0LA---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14760_08 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE0RD_1RC1RF_0RD---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_09 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1RE1RF_0RG0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14760_11 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0LB_1RA0RE_1RF0RA_---0RG_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14760_12 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_0LB0RA_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB0RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14760_14 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB0RA_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
