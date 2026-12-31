(* SBC7_11176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_11176_00 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0LE_1LC1LE_1LF0RF_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RC_0LD0RE_1RC1RE_1RF0LF_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11176_01 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11176_02 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD1RE_1LE1RF_0LB---_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11176_03 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11176_04 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB---_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11176_05 : ~halts (TM_from_str "1RB1RC_1RC0LD_0LB0RG_1LB1RE_0RF---_0RC1LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11176_06 : ~halts (TM_from_str "1RB1RC_1RC0LD_0LB0RG_1LB1RE_0RF---_0RC1LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11176_07 : ~halts (TM_from_str "1RB1RC_1RC0LD_0LB1RA_1RE1LC_0RF---_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11176_08 : ~halts (TM_from_str "1RB1RC_1RC0LD_0RD0LG_0RE0RF_1LF1RA_0LG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11176_09 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RA0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11176_10 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11176_11 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RA1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11176_12 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11176_13 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11176_14 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
