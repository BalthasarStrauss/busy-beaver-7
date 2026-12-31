(* SBC7_16860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16860_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RD_1RF1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16860_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RD_1RG---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16860_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC1LG_0LF0RB_1RF1LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16860_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC1LG_0LF0RB_1RF1LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16860_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC1LG_1LF0RB_1RG1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16860_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16860_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1LE0RC_1LB0LG_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_0LF0RD_1RE0LC_1RB0RG_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16860_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LB0LF_0RG---_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RB0RF_0LG---_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16860_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RE0LG_0RC0RF_---1RD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LE0RG_0LC0LF_---1LD_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_0RA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_0LA---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_0RA---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_0LA---_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_0RB---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_0LB---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_0RE---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_0LE---_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_1LA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_1RA---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16860_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LC_0LE1LG_1LF0RA_1LA---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RC_0RE1RG_1RF0LA_1RA---_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
