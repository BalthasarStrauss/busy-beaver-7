(* SBC7_7343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_7343_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LC_1RE0LA_1RF0RB_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_7343_01 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LC_1RE0LA_1RF0RB_1RG1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_7343_02 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1LC_1RG0LE_1LC1LA_---0RD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1RC_1LG0RE_1RC1RA_---0LD_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_7343_03 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1LC_1RG0LE_1LC1LA_---0RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1RC_1LG0RE_1RC1RA_---0LD_1LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7343_04 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD---_1LE1RE_0RG0LF_0LA1LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7343_05 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD---_1LE1RE_0RG0LF_0LA1LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7343_06 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_1LE0RE_1LB1RF_0LA0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7343_07 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_1LE0RE_1LB1RF_0LA1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7343_08 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_1LE0RG_---0LF_0LA1LE_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7343_09 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7343_10 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7343_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7343_12 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7343_13 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1LE_1RE1RG_0LA0RB_0RC1LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7343_14 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1RG_1LE1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
