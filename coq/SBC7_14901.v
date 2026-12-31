(* SBC7_14901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14901_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE0RD_1LB1RE_0RC1RF_1LA0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE0LD_1RB1LE_0LC1LF_1RA0RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14901_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RE0LG_0LA0RC_1LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LE0RG_0RA0LC_1RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14901_02 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RE0LG_0RD0RC_1LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LE0RG_0LD0LC_1RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14901_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RE0LG_1LD0RC_1LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LE0RG_1RD0LC_1RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14901_04 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RE0LG_1LD0RC_1LG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LE0RG_1RD0LC_1RG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14901_05 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD1LB_1LA0RA_1RF0LE_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1LE1LG_0LC1LE_0RF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1RE1RG_0RC1RE_0LF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE0LG_0LC1LE_0RF0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE0RG_0RC1RE_0LF0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_08 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE1LG_0LC1LE_0RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE1RG_0RC1RE_0LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE1LG_0LC1LE_0RF0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE1RG_0RC1RE_0LF0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE1LG_0LC1LE_0RF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE1RG_0RC1RE_0LF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_11 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1RE1LG_0LC1LE_0RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1LE1RG_0RC1RE_0LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RG1LD_1LE1LF_0RD1LE_0LC---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LG1RD_1RE1RF_0LD1RE_0RC---_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14901_13 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RG1LD_1RE1LF_0RD1LE_0LC---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LG1RD_1LE1RF_0LD1RE_0RC---_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=000010 d1a=- *)
Lemma sbc7_14901_14 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD0RD_1RF1LE_0LB0RG_1RA---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD0LD_1LF1RE_0RB0LG_1LA---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [1] [0] [0] [0] [1;0;0;0;1;0] [0;0;0;0;1;0] [0;0;1;1;0;1] (@nil Sym) [1;0;0;0;1;0] 15000%N. Qed.
