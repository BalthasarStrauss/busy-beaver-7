(* SBC7_13317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13317_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0RE_0LG0LB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13317_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0RE_0LG1LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13317_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_1RE1LF_1RB0RF_0LG1LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13317_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD0LD_1LE1RF_1LA1LG_1LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD0RD_1RE1LF_1RA1RG_1RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13317_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RD1RE_0RA1RF_1LB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LE_---1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RE_---1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LE_---1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RE_---1LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LF_---1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RF_---1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LF_---1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RF_---1LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1RA_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1LA_---1LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13317_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LE1RA_1LB---_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13317_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LE1RD_---1LB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13317_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF0LD_1RA0RE_0LC---_1LG1RB_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
