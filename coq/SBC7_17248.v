(* SBC7_17248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17248_00 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RE0LD_1RE0LF_1LD0RA_0LC0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_01 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1LE1LB_0LF0RA_0RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1RE1RB_0RF0LA_0LA---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_02 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1LE1LB_1LF0RA_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1RE1RB_1RF0LA_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_03 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1LE1LB_1LF0RB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1RE1RB_1RF0LB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_04 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1LE1LB_1LF1LF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1RE1RB_1RF1RF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_05 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1LE1LB_1RB1LF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1RE1RB_1LB1RF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_06 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1RD1LB_0LF0RA_0RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1LD1RB_0RF0LA_0LA---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_07 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1RD1LB_1LF0RB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1LD1RB_1RF0LB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_08 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1RD1LB_1LF1LF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1LD1RB_1RF1RF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_09 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LD1LC_1RD1LB_1RB1LF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_1RD1RC_1LD1RB_1LB1RF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17248_10 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RA1LD_0RE0LF_---1RA_1LB0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17248_11 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RB1LD_0RE0LF_---1RA_1LB0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17248_12 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RB1LD_0RE0LF_---1RA_1LB0RC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17248_13 : ~halts (TM_from_str "1RB1RG_0LC1LF_0LE0RD_1LB0RG_1LF---_1RD1RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17248_14 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LD1LC_1LE1LB_0LF0LF_0RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_1RD1RC_1RE1RB_0RF0RF_0LA---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
