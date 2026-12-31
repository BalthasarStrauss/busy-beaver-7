(* SBC7_15770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15770_00 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RF0RD_1LC0RE_1LD0LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LF0LD_1RC0LE_1RD0RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15770_01 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LA0LD_1RE1LG_1RF0RA_---1LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RA0RD_1LE1RG_1LF0LA_---1RA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15770_02 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0LC_1LE0LA_0LF1RE_1LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0RC_1RE0RA_0RF1LE_1RA1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_15770_03 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0RD_1LE0LB_1LF1RE_0RE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0LD_1RE0RB_1RF1LE_0LE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15770_04 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LE0RD_0RF1LE_1LA---_0RE1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_05 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LE1RA_0RB0LC_1RB0LF_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RE1LA_0LB0RC_1LB0RF_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15770_06 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF0RD_0RG0LE_0RC0LD_1LA---_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15770_07 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF0RD_0RG0LE_0RC0LE_1LA---_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_08 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF1RA_0RB0LE_1LF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RF1LA_0LB0RE_1RF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_09 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF1RA_0RB0LE_1LF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RF1LA_0LB0RE_1RF---_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15770_10 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE0RD_0LD1LB_1RD1RF_0RG0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_11 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15770_12 : ~halts (TM_from_str "1RB1LD_1LC0RB_0RC0LD_1RE1LF_0RF0LC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0LC0RD_1LE1RF_0LF0RC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_13 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RD1RD_0LG0RE_1LF0RB_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_1LD1LD_0RG0LE_1RF0LB_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15770_14 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LA1RD_0RE0RB_1LB1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_0RA1LD_0LE0LB_1RB1RF_0RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
