(* SBC7_19009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_00 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD1RA_0LA0RG_0LF0RB_1LD---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_01 : ~halts (TM_from_str "1RB0RE_0RC1LC_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_19009_02 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LE_1LA---_1RG0LF_0LD0LA_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RE_1RA---_1LG0RF_0RD0RA_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_19009_03 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LE_1LA0RF_1RG0LF_0LD1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RE_1RA0LF_1LG0RF_0RD1LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_19009_04 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LE_1LA1LA_1RG0LF_0LD1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RE_1RA1RA_1LG0RF_0RD1LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19009_05 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RF_0LE0LG_1RA1LB_0LE0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0LF_0RE0RG_1LA1RB_0RE0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19009_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA---_0RF0LE_0LG0RD_1RA0LC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19009_07 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0LA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0LA_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_09 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0LA_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19009_10 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0LF_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_11 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0RG_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_12 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0RG_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_13 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0RG_0RD1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19009_14 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LA0RB_0LC0RG_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
