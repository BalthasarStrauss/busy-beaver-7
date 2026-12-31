(* SBC7_14245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14245_00 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RE0RD_---0LC_0LB0RG_1LE0RB_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LE0LD_---0RC_0RB0LG_1RE0LB_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14245_01 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA1LD_1LE0RA_1RD0LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_0RA1RD_1RE0LA_1LD0RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14245_02 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD0RB_0LE0LB_1LF1RG_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD0LB_0RE0RB_1RF1LG_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14245_03 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD0RB_1RE0LG_1LE0RA_0RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD0LB_1LE0RG_1RE0LA_0LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_14245_04 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LD1RA_---0RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RD1LA_---0LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_05 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_06 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_07 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_08 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14245_09 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_14245_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0RG1RA_---0RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0LG1LA_---0LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_11 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_14245_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14245_13 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14245_14 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1RG1RA_---0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1LG1LA_---0LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.
