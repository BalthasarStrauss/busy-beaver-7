(* SBC7_11025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_00 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD---_1RE1LC_0RA0RF_1RG0RE_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_11025_01 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0RA_1LE1RF_0LF0LD_1RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD0LA_1RE1LF_0RF0RD_1LB0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_02 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0RE_0LA0RE_0LF0LC_1RA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_03 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA0RE_---0LF_1LD0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_04 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA0RE_0RB0LF_1LD0LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_05 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA0RE_0RB0LF_1LD0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_06 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA1RE_0RB0LF_0RE1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_07 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RF_0LA0RE_---0LC_1RB0RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_08 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RF_0LA0RE_---0LC_1RB1RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11025_09 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RF_0LA0RE_---0LC_1RB1RD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11025_10 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD0RG_0RE0LE_1LF1LC_0LA---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11025_11 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD0RG_1LE0LD_1RF1LD_---0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_11025_12 : ~halts (TM_from_str "1RB1RC_0RC1RA_0RD0RA_1RE---_0LF0LF_1RA0LG_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_11025_13 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0RE_0LE0LF_1LG0LF_0RE0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11025_14 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RE_0LA0RE_0RF0LC_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
