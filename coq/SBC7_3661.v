(* SBC7_3661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3661_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD---_0RF1RE_1LA0LD_1RG0RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3661_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RB_1RF1LA_1LD0LG_0RA1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3661_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RB_1RF1LA_1LD1LG_0RA1LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3661_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RB_1RF1LA_1LD1LG_0RA1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3661_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0RF_1RE0RA_1LF1LD_1RD1RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3661_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0RG_1RE0RA_1LF1LD_1RD0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3661_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LD_0LE0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3661_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LD_0LE0RA_1LF0LG_1RD0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3661_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LD_1LB0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3661_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0LA_1RF1LB_1LD1RC_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3661_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0LA_1RF1LB_1LD1RE_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3661_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1LF_0LB1LA_0LB1LF_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1RF_0RB1RA_0RB1RF_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_3661_12 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RE_0LA1RB_1RG0LF_1LD0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3661_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_1LA0LE_0RG1RC_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3661_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_1LA0LE_0RG1RC_0LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
