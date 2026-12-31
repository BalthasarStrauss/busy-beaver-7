(* SBC7_11026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11026_00 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_---0LC_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11026_01 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_0LB0LC_0RG---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11026_02 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_0RC0LC_0RD1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11026_03 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_1LD0LE_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_11026_04 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0LE_0LC---_1LF0RA_1RC1LG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_11026_05 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0LE_1LC---_1LF0RA_1RC1LG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11026_06 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1LF_1LE0LE_1RA1LC_0LG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1RF_1RE0RE_1LA1RC_0RG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11026_07 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1LF_1LE0LE_1RA1LC_1LG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1RF_1RE0RE_1LA1RC_1RG0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11026_08 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11026_09 : ~halts (TM_from_str "1RB1RC_0RC1RC_0LD0RE_1RE0LE_0RF1LG_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11026_10 : ~halts (TM_from_str "1RB1RC_0RC1RC_0RD0LC_1LE0RG_0LF---_1RG1LB_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11026_11 : ~halts (TM_from_str "1RB1RC_0RC1RC_0RD0RE_0LE0RA_1LF---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11026_12 : ~halts (TM_from_str "1RB1RC_0RC1RC_0RD1RG_0LE1RA_1RD0LF_1LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11026_13 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RE_1LE0RG_1RF1LC_1RA0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11026_14 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RF_1LE0RB_1RC0LB_1RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
