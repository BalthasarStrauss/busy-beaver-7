(* SBC7_11692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11692_00 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_1LA0RA_---1LC_0LD0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_1RA0LA_---1RC_0RD0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11692_01 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD0LG_1LA0RE_1RC1LF_1RC0LE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11692_02 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD---_0LE0LG_1RF1LD_0RA0RF_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11692_03 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD---_0LE0LG_1RF1LD_0RA0RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11692_04 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD---_1LE0RE_0RF0LE_1LC1RG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11692_05 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_06 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_0LF---_1LG1RF_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_07 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF---_1RC0LG_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_08 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF---_1RC0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_09 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF---_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_10 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF---_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_11 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF1LG_1RC0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11692_12 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF1LG_1RC0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_13 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF1RG_1RC0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11692_14 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RA_0LA0RB_1LF1RG_1RC0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
