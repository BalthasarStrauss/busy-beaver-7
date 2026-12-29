(* SBC7_6242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6242_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1RG_1LC1RB_0RA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6242_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1RG_1LC1RE_0RA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6242_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1RG_1LC1RE_0RA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6242_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RD_0LB0LE_1LF---_1LG0RG_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LD_0RB0RE_1RF---_1RG0LG_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6242_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0LB0LE_---1LF_1LG0RG_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0RB0RE_---1RF_1RG0LG_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6242_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RB0RD_0LE1LD_1RE1RA_0RC0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_0LC1RA_1RG---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF0RG_0RD1RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LG0RE_1RF1RA_0RD1LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6242_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_1LG0RE_1RF1RA_0RD1LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6242_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB---_0RA0RF_0RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6242_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB1LB_---0RA_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6242_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB1LB_---0RA_1RA1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
