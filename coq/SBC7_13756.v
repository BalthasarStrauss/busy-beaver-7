(* SBC7_13756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB0RF_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB0LF_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LB_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RB_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LC_---0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RC_---0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LC_---1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RC_---1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13756_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LC_---1RB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RC_---1LB_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LF_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RF_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LF_0LA0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RF_0RA0LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LF_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RF_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_08 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LG_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RG_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_09 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1LG_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1RG_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_10 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1RC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1LC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_11 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LF_1RB1LE_0LB1RC_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RF_1LB1RE_0RB1LC_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_12 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LG_0RF1LE_0LB1LF_0LA---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RG_0LF1RE_0RB1RF_0RA---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_13 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LG_1RF1LE_0LB0LF_1RC---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RG_1LF1RE_0RB0RF_1LC---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13756_14 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1LG_1RF1LE_0LB1LF_1RC---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1RG_1LF1RE_0RB1RF_1LC---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
