(* SBC7_6507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6507_00 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE0LE_0RF1RE_1LB1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6507_01 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE1LB_0RF1RE_1LB1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_6507_02 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE1LB_0RF1RE_1LB1RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [1;1;0;1;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6507_03 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE1LC_1RF1RA_0LD---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6507_04 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE1LC_1RF1RA_1LD---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6507_05 : ~halts (TM_from_str "1RB0RG_0LC0LD_---1RD_1RE0RA_1LF0RA_1LG0LF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_---1LD_1LE0LA_1RF0LA_1RG0RF_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6507_06 : ~halts (TM_from_str "1RB0RG_0LC0LD_0RA0RD_1LA1LE_1RF0LB_1RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6507_07 : ~halts (TM_from_str "1RB0RG_0LC0LD_0RF1LA_1RC0RE_0LF---_1LG1RD_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6507_08 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6507_09 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6507_10 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RD1LB_0RE1LC_1RA1RF_1RD---_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6507_11 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RD1LB_1RE0LA_0LE1RF_1RG---_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6507_12 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE1LA_0LC1LD_0RF---_1RD1RA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE1RA_0RC1RD_0LF---_1LD1LA_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6507_13 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE1LD_0RE1LD_1RA0LF_0LG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6507_14 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
