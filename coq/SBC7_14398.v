(* SBC7_14398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14398_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0LC1LF_0LF0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0RC1RF_0RF0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14398_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0LC1LF_0LF0RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0RC1RF_0RF0LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14398_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0LC1LF_0LF0RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0RC1RF_0RF0LA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14398_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0LC1LF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0RC1RF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14398_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0RF1LC_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0LF1RC_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14398_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA---_0RF1LF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA---_0LF1RF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14398_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0RD_0RB0LE_1RC---_1LA0RA_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14398_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0RD_0RB0LE_1RC---_1LG0RA_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14398_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0RD_1LG0LE_1RC---_0LF1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0LD_1RG0RE_1LC---_0RF1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14398_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14398_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LD0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14398_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14398_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_1RB0LE_0LA0RC_1LF1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF1RD_1LB0RE_0RA0LC_1RF1RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14398_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_1RB0LE_0LA0RC_1LF1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF1RD_1LB0RE_0RA0LC_1RF1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_14398_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0LE1LE_1LF0LB_1RG1RF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
