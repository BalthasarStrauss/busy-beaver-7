(* SBC7_5846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5846_00 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD0LE_1RE1LA_1LF1RA_0LC0LG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5846_01 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD0LE_1RE1LA_1LF1RA_0LC1LG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5846_02 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD0LE_1RE1LA_1LF1RG_0LC1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5846_03 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_0RE---_1LF0RB_1LG0LF_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5846_04 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_0RE0LF_1LF0RB_1LG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5846_05 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_1LC---_1LF0RB_1LG0LF_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5846_06 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_1LC0LF_1LF0RB_1LG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_5846_07 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RG_1LE0RB_0LA0LF_0LD1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5846_08 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_0LD1LE_1RF0LG_1RA0RF_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5846_09 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_0LD1LE_1RF0LG_1RA0RF_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5846_10 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_0LE0RG_1RG1LF_1RD0LF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5846_11 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_1LE0LB_1RG1LF_1RA0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5846_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD0LF_1LE0RG_1RA0LC_0RC0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5846_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD0LF_1LE0RG_1RA0LC_1LE0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5846_14 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD1RB_1LA1LG_1LC1RF_0RE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_0RD1LB_1RA1RG_1RC1LF_0LE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
