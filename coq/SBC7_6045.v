(* SBC7_6045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LG_0LE0RF_1RF0RD_1RG1RA_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6045_01 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD1RE_0LG0LA_1LF0RB_0LD1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_6045_02 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LF_0LE0RD_0RG1RF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6045_03 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LF_0LE0RG_0RG1RF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6045_04 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LF_1LE0RG_0RG0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6045_05 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LF_1LE0RG_0RG0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6045_06 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LG_1LB0RF_0RF---_1RA1LD_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_07 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6045_08 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RF_0RB0LE_1RE1LC_0RG0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6045_09 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6045_10 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_11 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1RG_1RF1LE_1LC1RF_0RE1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_0RD1LG_1LF1RE_1RC1LF_0LE1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_12 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD0LC_1LE1RF_0LB0RC_1RG---_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_13 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6045_14 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LG_0LE---_0RF1RA_1LA1RF_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
