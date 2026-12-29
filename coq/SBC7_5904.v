(* SBC7_5904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5904_00 : ~halts (TM_from_str "1RB0RE_1LC0LD_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5904_01 : ~halts (TM_from_str "1RB0RE_1LC0LD_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5904_02 : ~halts (TM_from_str "1RB0RE_1LC0LD_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5904_03 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1RE1LF_1RA---_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5904_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LA_0LB1LD_1RC0RF_1RG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RE1RA_0RB1RD_1LC0LF_1LG---_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5904_05 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_0LC0LC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5904_06 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_0LC0LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5904_07 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_1RC0LC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5904_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_1RC0LC_1RE1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5904_09 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_1RC0LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5904_10 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5904_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LD_0RA0RG_1RF0LB_1RD0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5904_12 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LF0LD_1LE0RD_0RF---_1RG0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5904_13 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LF0LD_1LE1LF_0RF---_1RG0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5904_14 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_1LB0LD_0RC0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
