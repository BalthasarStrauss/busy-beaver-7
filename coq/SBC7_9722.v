(* SBC7_9722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_9722_00 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LC1RA_0RD0RG_1RA0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_9722_01 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LC1RA_0RD0RG_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_9722_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LC1RA_0RD0RG_1RC0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_9722_03 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0RB0LA_1RF0RG_1LD0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9722_04 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0RB_1RB0RA_0RB1RG_1LB---_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9722_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_0LE1RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_0RE1LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9722_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0RF0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0LF0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9722_07 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0RG---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0LG---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9722_08 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0RG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0LG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9722_09 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0RG---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0LG---_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9722_10 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_1RF0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_1LF0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9722_11 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9722_12 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9722_13 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9722_14 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
