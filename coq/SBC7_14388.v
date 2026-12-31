(* SBC7_14388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14388_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0RD_1RE0LD_0RF---_0LG1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14388_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0RD_1RE0LD_0RF---_1LC1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14388_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0RD_1RE0LD_0RF---_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF0RC_0RA0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF0LC_0LA0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF0RC_0RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF0LC_0LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF1LC_0RA0LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF1RC_0LA0RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF1LC_0RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF1RC_0LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF1LC_0RA0LD_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF1RC_0LA0RD_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14388_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LD_1LA1LD_1RF0LB_0RB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14388_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LB0LA_0RF1RA_1RB0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1RB0RA_0LF1LA_1LB0RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1RC1LE_0LA0RF_1LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1LC1RE_0RA0LF_1RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14388_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1RC1LE_0LA1RF_0RE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1LC1RE_0RA1LF_0LE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14388_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_0LE1RA_1RA1LF_1RF0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14388_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_0RB1LA_0LF1RD_1RD1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_0LB1RA_0RF1LD_1LD1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14388_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_0RB1LA_0LF1RD_1RD1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_0LB1RA_0RF1LD_1LD1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.
