(* SBC7_11843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11843_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LE1LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11843_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE0LA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11843_02 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE1LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11843_03 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_0LG0RA_1LB0RF_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_0RG0LA_1RB0LF_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11843_04 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_0LG0RA_1LB0RF_0LB1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_0RG0LA_1RB0LF_0RB1RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_05 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_---1RF_0RG0RC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_---1RF_0RG0RC_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_07 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_0LG1RF_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_08 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_0LG1RF_0RD0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_09 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_0RG1RF_0RD0RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_10 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_0RG1RF_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_11 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_0RG1RF_0RD0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11843_12 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_1LG1RF_0RD0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_13 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_1LG1RF_0RD0RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11843_14 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RE0LC_1RG1RF_0RD0RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.
