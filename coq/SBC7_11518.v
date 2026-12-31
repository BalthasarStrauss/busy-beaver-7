(* SBC7_11518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11518_00 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD0RC_0RA---_0RF1RE_1LF1LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD0LC_0LA---_0LF1LE_1RF1RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11518_01 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_0RE---_1RF0RE_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RC_0LE---_1LF0LE_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11518_02 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_1LE0LB_0RA0RF_1RD1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RC_1RE0RB_0LA0LF_1LD1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11518_03 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LD_0RE---_1RF0RE_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RD_0LE---_1LF0LE_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11518_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF0LD_0RE---_1LC0RA_1RE1LB_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RF0RD_0LE---_1RC0LA_1LE1RB_0LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11518_05 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF1LD_0RA0RD_0RB0RF_1RD1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11518_06 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF1LD_0RA0RD_0RB0RF_1RD1LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11518_07 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF1LD_0RA0RD_0RB0RF_1RD1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11518_08 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RB0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LB0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11518_09 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RB1LD_0RE---_1RF0RE_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LB1RD_0LE---_1LF0LE_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11518_10 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0LA0RE_0RF---_1LB1RC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11518_11 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0LA0RE_0RF---_1LB1RC_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11518_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0LA0RE_0RF---_1LB1RC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11518_13 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA---_0RF---_1RC0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11518_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA---_0RF---_1RC0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
