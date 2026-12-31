(* SBC7_15045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15045_00 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_1LC0RE_1RA1RC_0RD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15045_01 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_1LC0RE_1RA1RC_0RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_15045_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_0LC0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_0RC0RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15045_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_1LB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_1RB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15045_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_1RF1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_1LF1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_15045_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0RD_1RE1LB_1RA1LG_0LC0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0LD_1LE1RB_1LA1RG_0RC0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15045_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE0RD_---1RC_0LF1LC_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15045_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE1LD_0LB0LG_1RE1LA_1LG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RE1RD_0RB0RG_1LE1RA_1RG1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15045_08 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RA0LD_1LA---_0LG1RA_0LC1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LA0RD_1RA---_0RG1LA_0RC1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15045_09 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RC1RD_---1LB_1RA0LG_1LG1RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LC1LD_---1RB_1LA0RG_1RG1LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15045_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RD1LC_1RG1LE_1RF0LC_0LA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15045_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RD1LC_1RG1LE_1RF0LC_1LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15045_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB1LE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB1RE_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15045_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RG0LD_1RA0LE_1RB0LA_0LG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15045_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE0LD_0LC0LG_1RA0LA_1RA1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RE0RD_0RC0RG_1LA0RA_1LA1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
