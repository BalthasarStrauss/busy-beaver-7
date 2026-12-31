(* SBC7_15111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15111_00 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD0LD_0RB1LG_0RF1RG_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RD0RD_0LB1RG_0LF1LG_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15111_01 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RB0LC_1LB1RF_0RD0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15111_02 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RB0LC_1RF0LB_0RD0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15111_03 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RB0LC_1RF1RF_0RD0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0RB_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0RB_0RA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_07 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0RB_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_08 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0RF_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_09 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1LC_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_10 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1LC_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_11 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1LC_0RA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_12 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1LC_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_13 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1RA_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15111_14 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF1RA_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
