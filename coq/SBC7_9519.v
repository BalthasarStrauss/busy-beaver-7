(* SBC7_9519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9519_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RB0LD_1LE1LC_1RB1LB_1RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LB0RD_1RE1RC_1LB1RB_1LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9519_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RE1RD_---0RB_0LG1LF_0LA0RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LE1LD_---0LB_0RG1RF_0RA0LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9519_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG0RD_---0LE_1LA1RC_1RA1RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_9519_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0LE---_0LC0LC_1RG0LG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0RE---_0RC0RC_1LG0RG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9519_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE---_0LC0RF_0RG1RB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE---_0RC0LF_0LG1LB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9519_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE---_0LC0RF_0RG1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE---_0RC0LF_0LG1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9519_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0RD_1RG0LE_0LC0LG_1RC---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0LD_1LG0RE_0RC0RG_1LC---_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9519_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0RD_1RG0LE_0LC1RC_1RC---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0LD_1LG0RE_0RC1LC_1LC---_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9519_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1LD_1RA---_0LG1LA_0RG1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1RD_1LA---_0RG1RA_0LG1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9519_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1LD_1RA---_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1RD_1LA---_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=111 *)
Lemma sbc7_9519_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1RD_0LE0RB_0LC0LG_1LB1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1LD_0RE0LB_0RC0RG_1RB1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1111 d1a=111 *)
Lemma sbc7_9519_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1RD_0LE0RB_0LC1LG_1LB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1LD_0RE0LB_0RC1RG_1RB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_9519_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1LE0LG_1RB0LB_0RA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1RE0RG_1LB0RB_0LA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_9519_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1LE1LG_1RB0LB_0RA1RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1RE1RG_1LB0RB_0LA1LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9519_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LC_1RA0LC_---1RF_1RG0RA_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
