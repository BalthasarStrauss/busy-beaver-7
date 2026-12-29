(* SBC7_1110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1110_00 : ~halts (TM_from_str "1RB0LA_0LC1LB_0LG0RD_1RE0RB_0RF0RA_1RC---_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RB_0RG0LD_1LE0LB_0LF0LA_1LC---_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1110_01 : ~halts (TM_from_str "1RB0LA_0LC1LC_1RD1LB_0RE0LA_1RG1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1110_02 : ~halts (TM_from_str "1RB0LA_0LC1LC_1RD1LB_0RE0LA_1RG1RF_0RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1110_03 : ~halts (TM_from_str "1RB0LA_0LC1LD_0RB1LC_0LE---_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1110_04 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1110_05 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1110_06 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RE1RD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1110_07 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RE1RD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1110_08 : ~halts (TM_from_str "1RB0LA_0LC1LE_0LE0RD_1RE---_1LF0RG_1RC1LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1110_09 : ~halts (TM_from_str "1RB0LA_0LC1LE_0RE1LD_1RE1LA_---0RF_1RG0LA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1110_10 : ~halts (TM_from_str "1RB0LA_0LC1LE_1LA0RD_1RE---_1LF0RG_1RC1LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1110_11 : ~halts (TM_from_str "1RB0LA_0LC1LE_1RB1LD_1RE1LB_0RF0RE_1RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1110_12 : ~halts (TM_from_str "1RB0LA_0LC1LF_0LD0LB_0RE1LG_1RA1RD_1LA0RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RF_0RD0RB_0LE1RG_1LA1LD_1RA0LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1110_13 : ~halts (TM_from_str "1RB0LA_0LC1LF_0RG1LD_1RE1LB_1RC1RF_0RE0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1110_14 : ~halts (TM_from_str "1RB0LA_0LC1LF_0RG1LD_1RE1LB_1RC1RF_0RE0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
