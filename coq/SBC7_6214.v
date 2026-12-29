(* SBC7_6214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6214_00 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD0LF_0LE0RG_1LC1RE_0RD1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6214_01 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD0RA_0LE0LE_0LF1LE_1RG1RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6214_02 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_1RE0RA_1RF0LG_0LE1RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6214_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_1RE0RA_1RF0LG_0LG1RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6214_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_1RE0RA_1RF0LG_1LD1RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6214_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_1RE0RA_1RF0LG_1LE1RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6214_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LB1LA_1RE0LC_1LD1RG_---0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6214_07 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC0LD_0LE0LG_1LA0RF_1RA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC0RD_0RE0RG_1RA0LF_1LA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6214_08 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC0LD_0LE0LG_1LF0RF_1RA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC0RD_0RE0RG_1RF0LF_1LA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6214_09 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1LD_1LE1RG_1RA0LC_---0RA_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6214_10 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE---_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6214_11 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE---_1RF0LF_0RC1LG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6214_12 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE0RA_1RF0LB_0RC0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6214_13 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE0RA_1RF0LB_0RC1LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6214_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
