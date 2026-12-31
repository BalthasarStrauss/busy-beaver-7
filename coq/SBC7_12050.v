(* SBC7_12050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_12050_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE0RD_1LA1LC_1RG---_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_12050_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE0RE_0LB---_1LG0RC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_12050_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE0RG_1LA1LC_1RG---_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_12050_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE1LA_1LA1LC_1RG---_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_12050_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE1LA_1LF1LC_1RG---_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_12050_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE1LC_0LB---_1LG0RC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_12050_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_1LE---_1RB1LB_0RG0LC_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA0RD_1RE---_1LB1RB_0LG0RC_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12050_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_1LE---_1RB1LB_0RG0LC_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA0RD_1RE---_1LB1RB_0LG0RC_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB0LC_1RD0LF_0RG0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB0LC_1RD1RA_0RG0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB0LC_1RD1RA_0RG0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB0LC_1RD1RA_1RG0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB0LC_1RG1RA_0RB0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_12050_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_1LB1RG_1RG1RA_0RB0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12050_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RF0LD_1LE1LC_1RB1RA_1RE0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
