(* SBC7_4996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_00 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LA_0LG0LE_1LC1RB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_01 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LA_0LG0LE_1LC1RE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_02 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LA_1RA0LE_1LC1RB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_03 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LA_1RA0LE_1LC1RE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4996_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LA_1RE1LE_1LC1RG_1RD0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_05 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LD_0RE1RA_0LB0LE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4996_06 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF0RD_1RA0RE_0LB1RG_0LD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4996_07 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF1RD_---0LE_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_0RF1LD_---0RE_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4996_08 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LG0RD_0RB1LA_0RG0LF_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_0RG0LD_0LB1RA_0LG0RF_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_4996_09 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RF0LD_1RA1LG_---1RF_0RD1RB_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4996_10 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LF0RD_---0RE_0LB1RC_1LG1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4996_11 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RD0LB_1RA0RD_0RF1RB_1RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4996_12 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RD0LB_1RA0RD_0RF1RB_1RF1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_13 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RF0LD_0LE0LG_1LC0RD_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4996_14 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RF0LD_0LE0LG_1LC1LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
