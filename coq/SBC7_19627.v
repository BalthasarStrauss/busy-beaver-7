(* SBC7_19627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19627_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LB_0LE0RD_1LF0LG_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RB_0RE0LD_1RF0RG_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19627_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LB_1LB1LE_0LA0LG_1RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RB_1RB1RE_0RA0RG_1LC1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19627_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC0LE_0RD---_0RG1RB_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC0RE_0LD---_0LG1LB_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19627_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC0LE_1LA---_0RG1LF_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC0RE_1RA---_0LG1RF_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19627_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC0LE_1LA---_0RG1RB_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC0RE_1RA---_0LG1LB_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LF0RD_0RG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RF0LD_0LG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LF0RD_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RF0LD_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LF0RD_0RG---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RF0LD_0LG---_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LG0RD_0RF1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RG0LD_0LF1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LF0RD_0RG---_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RF0LD_0LG---_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LF1RF_0RG0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RF1LF_0LG0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LG0RD_0RF1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RG0LD_0LF1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LG0RD_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RG0LD_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19627_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19627_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
