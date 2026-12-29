(* SBC7_5747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5747_00 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1RD_1LE1RG_0RA0LB_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5747_01 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1RD_1LE1RG_0RA0LB_1RA0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_5747_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RA0RD_0LE0RG_1LF---_1LB0LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1LA0LD_0RE0LG_1RF---_1RB0RA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5747_03 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RB1LD_0RE1LF_1RA0LF_1LG---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1LB1RD_0LE1RF_1LA0RF_1RG---_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_5747_04 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RE1LD_1LB1LE_0RA0LF_0RC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1LE1RD_1RB1RE_0LA0RF_0LC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5747_05 : ~halts (TM_from_str "1RB0RE_0LC0RD_---1RD_1LE0LB_1RG1LF_1RA0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5747_06 : ~halts (TM_from_str "1RB0RE_0LC0RD_0LD1RD_1LA1LG_1LC1RF_0RE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LD_0RD1LD_1RA1RG_1RC1LF_0LE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5747_07 : ~halts (TM_from_str "1RB0RE_0LC0RD_0LG1LD_1LE---_1RF0LC_1RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5747_08 : ~halts (TM_from_str "1RB0RE_0LC0RD_0RG1LA_0LE---_0LF0RC_1RC1LE_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_5747_09 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LG1LD_0RE0LB_1RA1RF_1LD---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5747_10 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RD1LB_0LE0LA_0RF1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5747_11 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5747_12 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB---_1LF0LC_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5747_13 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB---_1LF0RD_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5747_14 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB---_1LF1RD_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.
