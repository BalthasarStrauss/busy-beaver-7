(* SBC7_14166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RG_1LE0RA_0LA1LF_1LC---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LG_1RE0LA_0RA1RF_1RC---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RG_1LE0RA_0LA1LF_1LC---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LG_1RE0LA_0RA1RF_1RC---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RG_1LE0RG_0LA1LF_1LC---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LG_1RE0LG_0RA1RF_1RC---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LA_1LE0LF_---1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RA_1RE0RF_---1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LC_1LE0RA_0RA1LF_1LG---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RC_1RE0LA_0LA1RF_1RG---_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LC_1LE0RA_0RA1LF_1LG---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RC_1RE0LA_0LA1RF_1RG---_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LC_1LE0RG_0RA1LF_1LG---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RC_1RE0LG_0LA1RF_1RG---_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE---_0LA1LF_1LG0LB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE---_0RA1RF_1RG0RB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE---_0LA1LF_1LG0LD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE---_0RA1RF_1RG0RD_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE---_0LA1LF_1LG1LC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE---_0RA1RF_1RG1RC_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE---_0LA1RF_1LG1LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE---_0RA1LF_1RG1RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE1LC_0LA1LF_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE1RC_0RA1RF_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14166_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_1LE1LG_0LA1LF_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LG_1RE1RG_0RA1RF_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14166_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LA_0RE---_1LE0LA_1LA0LG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RA_0LE---_1RE0RA_1RA0RG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14166_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LA_0RE---_1LE0LA_1LA0LG_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RA_0LE---_1RE0RA_1RA0RG_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
