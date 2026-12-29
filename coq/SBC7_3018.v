(* SBC7_3018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA0LD_0RB0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA0LD_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA0LG_0RB0LC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA0LG_0RB0LE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3018_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA1LG_0RB0LC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA1LG_0RB0LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LE_1LA1LG_0RB0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3018_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RG_1LE1LF_1RF---_1LA0LD_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_3018_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD1LE_1LE0LC_1LA1RF_---0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3018_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA---_1RF0LE_1RC0LB_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3018_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RA_0RE1LD_0LC1RF_0LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3018_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LG1LE_1LA0LF_0RA0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RG1RE_1RA0RF_0LA0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3018_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LG1LE_1LA0LF_1RD0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RG1RE_1RA0RF_1LD0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1011 d1a=1 *)
Lemma sbc7_3018_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LC1LE_1LF0LG_1RF0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3018_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LG1LE_1LA0LF_0RA0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_1RG1RE_1RA0RF_0LA0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
