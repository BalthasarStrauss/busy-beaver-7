(* SBC7_6508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6508_00 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6508_01 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1LD_1LE1LG_0LC0LG_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1RD_1RE1RG_0RC0RG_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_6508_02 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RG0RD_1LA1LE_1RF0LB_1RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6508_03 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RG1LD_0LE1LB_0RF1RE_1LB1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6508_04 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LB1RD_1RC---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6508_05 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6508_06 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RA1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LA1LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6508_07 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LD1LB_0RE0LA_1RF1LG_0RA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_0RD1RB_0LE0RA_1LF1RG_0LA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6508_08 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LD1LB_1RA0LA_1RF1LC_0RA1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_0RD1RB_1LA0RA_1LF1RC_0LA1LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6508_09 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LE1LD_1LC---_1RF0LA_0RA1LB_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_0RE1RD_1RC---_1LF0RA_0LA1RB_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6508_10 : ~halts (TM_from_str "1RB0RG_0LC0LE_0RD0RC_1LA---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6508_11 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LA0RD_0RC---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6508_12 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LB1RD_1RC---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6508_13 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LE0RD_1RC---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_6508_14 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1RD_1LB1RE_0RA1LF_1LC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
