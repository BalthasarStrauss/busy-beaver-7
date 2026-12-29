(* SBC7_6903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6903_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RD_1LF0RE_---0LC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6903_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RD_1RF0RE_---0LC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6903_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RF_1LA1RE_0LC0LE_0RA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=011 d1a=- *)
Lemma sbc7_6903_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RA_1LF0RE_0LF0LE_0RC1LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6903_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RD_1LF0RE_---0LC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6903_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RD_1RF0RE_---0LC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_6903_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RE_0LC0LB_1LF1RF_1RG0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB1LE_0RC0RB_1RF1LF_1LG0LA_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_6903_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RG_1RF0LE_0RF0LD_1RE0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6903_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LD_0RE1RF_1LF1RA_0LC0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6903_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LD_0RE1RF_1LF1RA_0LC1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6903_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LD_0RE1RF_1LF1RA_0LC1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6903_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LE_1LC0RF_1LC0LE_1RA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6903_12 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LE_1LC0RF_1LC0LE_1RA0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6903_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LE_1LC0RF_1LC0LE_1RA1LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6903_14 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
