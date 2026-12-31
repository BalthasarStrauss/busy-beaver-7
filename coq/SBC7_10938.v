(* SBC7_10938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_00 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_01 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RF1LD_0LE1RE_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_02 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10938_03 : ~halts (TM_from_str "1RB1RC_0LC1RB_0RA1LD_1LE0LG_1RF0LB_---0RA_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LB_0LA1RD_1RE0RG_1LF0RB_---0LA_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10938_04 : ~halts (TM_from_str "1RB1RC_0LC1RB_1LE0RD_1RC0RA_1LG1LF_1LE---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LB_1RE0LD_1LC0LA_1RG1RF_1RE---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10938_05 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RD0LD_0RE0LF_1LB1LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10938_06 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10938_07 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RD0LD_0RE0LF_1LB1RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_08 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF---_0RA0RE_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_09 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF0LB_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_10 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF0LC_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_11 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_12 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_13 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0LG_0RF0RD_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10938_14 : ~halts (TM_from_str "1RB1RC_0LC1RB_1RE1LD_0LB0RE_0RF0LG_0RA0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
