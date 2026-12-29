(* SBC7_3753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LC_0LF0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LC_0LG---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LC_1LF0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LE_0LF0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LE_0LG---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3753_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RC0LE_1LD0LE_1LF0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3753_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RF0LA_1LD1LG_0RC1RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3753_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1LG0LE_1LF1LE_0LC1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1RG0RE_1RF1RE_0RC1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3753_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1LG1LA_1LF1LE_0LC1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1RG1RA_1RF1RE_0RC1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3753_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_---0RA_1LA1LE_1RA1RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3753_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_0RE0LA_0LC1LA_0RB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3753_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1LA0LE_---1LD_0LA1RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3753_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1LA0LE_---1LD_1LA1RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3753_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RB0LA_0LC1LA_0RB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3753_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RB0LA_0LC1LA_0RB---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
