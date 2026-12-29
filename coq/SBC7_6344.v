(* SBC7_6344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6344_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_1LB0RE_1LD1RA_1LB0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6344_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_1LB0RE_1LF1RA_1LB0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_6344_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LB0LG_---0LA_1RA0LE_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6344_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LC1LF_1LD---_0LG0LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_0RC1RF_1RD---_0RG0RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6344_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LB1RB_1RA1RA_1RA0RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6344_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LB1RB_1RA1RA_1RA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6344_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1RC0LF_1RA0RE_0LA1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6344_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1RE1LF_1RA0RD_1LC1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_6344_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_1LB0RF_---0RA_1LA1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_1RB0LF_---0LA_1RA1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6344_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_0RE0LD_0LB1RF_0RB1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=11 *)
Lemma sbc7_6344_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_1LE1LC_0LC0LC_1RA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_6344_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF1LD_1RE0LD_1LC1LE_---1RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6344_12 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_0LE1LB_1RF0LG_0RA1RE_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6344_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_0LE1LB_1RF0LG_0RA1RE_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6344_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_0LE1LB_1RF0LG_0RA1RE_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
