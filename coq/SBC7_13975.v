(* SBC7_13975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA---_0RC1RD_1RB1RE_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1LA_0RD1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13975_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1LD_1RB1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RE_0RC0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RE_0RC1RG_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13975_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LD_0LA1RD_1RF0RA_1LF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0RD_0RA1LD_1LF0LA_1RF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13975_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LE_1LA---_0RF1LD_1RA0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13975_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RA_1LA0RC_1LF1LG_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LA_1RA0LC_1RF1RG_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_13975_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RG_1LE1LG_0LB0LF_0RD---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LG_1RE1RG_0RB0RF_0LD---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13975_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RG_1LE1LG_0LB1LF_1LD---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LG_1RE1RG_0RB1RF_1RD---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LA0RE_0RF1RD_1LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LA0RE_0RF1RD_1LD---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LA1RE_0RF0LB_1LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13975_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LE1LE_0RC1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13975_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1LA---_0RF1LD_1LB0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
