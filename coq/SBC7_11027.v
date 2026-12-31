(* SBC7_11027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_00 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RB_1RC0LB_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_01 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RB_1RC0LB_1RA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_02 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RB_1RC0LB_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_03 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RB_1RC0LB_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_04 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RG_1RC0LB_1RA1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_05 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RG_1LE0LD_1RF1LD_---0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11027_06 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD1LE_1LA1RF_1RA0LC_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11027_07 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD1LE_1LA1RF_1RD0LC_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11027_08 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD1RE_1LC1LF_0RG0RD_0LA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_09 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LA0RE_1LE---_0LG0RF_0RA0LD_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11027_10 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LA0RE_1LE---_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_11 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LA0RE_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_11027_12 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0RG_0RE0RB_1LF0LE_1RC0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11027_13 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RB_0LE---_1LA1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11027_14 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RF_0LA0RE_---0LC_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
