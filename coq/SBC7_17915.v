(* SBC7_17915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17915_00 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RG1LD_0LE0LA_0LF---_0RF0LC_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1LG1RD_0RE0RA_0RF---_0LF0RC_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17915_01 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LB_1LF0LG_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RB_1RF0RG_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17915_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LB_1LF0LG_1RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RB_1RF0RG_1LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17915_03 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LG_1LF0LE_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RG_1RF0RE_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17915_04 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LG_1LF0LE_1RB0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RG_1RF0RE_1LB0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17915_05 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LG_1LF0LE_1RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RG_1RF0RE_1LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17915_06 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LG_1LF0LG_1RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RG_1RF0RG_1LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17915_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE1LG_1LF0LE_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE1RG_1RF0RE_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17915_08 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RA0LD_0RC1LE_1LF---_0LC0LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LA0RD_0LC1RE_1RF---_0RC0RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17915_09 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RA0LD_0RC1LE_1LF---_0LC0LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LA0RD_0LC1RE_1RF---_0RC0RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17915_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LG0LD_0LE0LB_1LF---_1RA0RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LD_0RG0RD_0RE0RB_1RF---_1LA0LF_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17915_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1LD_0LE1LF_1RF1LB_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RF1RD_0RE1RF_1LF1RB_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_17915_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_1LE0RE_0LF1RG_0RA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RB_1RE0LE_0RF1LG_0LA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;0;1] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0001 d1a=001 *)
Lemma sbc7_17915_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_0LE0LD_1RA1LG_1RG---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_0RE0RD_1LA1RG_1LG---_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [0] [1] [1;1] [1] [0;0;1;1] [0;0;0;1] [1;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17915_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LG1LD_0LE---_1LF0RE_0LB0RA_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RG1RD_0RE---_1RF0LE_0RB0LA_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
