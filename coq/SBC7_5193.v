(* SBC7_5193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5193_00 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD0RF_1LE---_0LF0LB_1RB1RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD0LF_1RE---_0RF0RB_1LB1LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5193_01 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD0RF_1LE---_0LF1LD_1RB1RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD0LF_1RE---_0RF1RD_1LB1LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5193_02 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RE_0LE1RA_1LG0LF_1LD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5193_03 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RE_0LE1RA_1LG0LF_1LD0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5193_04 : ~halts (TM_from_str "1RB0RC_0RC1RC_0LD1RF_1LE0LD_0LA1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_5193_05 : ~halts (TM_from_str "1RB0RC_0RC1RC_1LD0RA_0RE0LE_1LG0LF_1LE---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LC_1RD0LA_0LE0RE_1RG0RF_1RE---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5193_06 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LD0RF_0LE---_1RF0LB_0RG1LA_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5193_07 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LD0RF_0LE---_1RF0LB_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5193_08 : ~halts (TM_from_str "1RB0RC_0RC1RE_0LD1RG_1LE0RB_0LA0RF_---0RD_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5193_09 : ~halts (TM_from_str "1RB0RC_0RC1RE_0RD0LE_1LA0RG_1LF0RC_1RD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5193_10 : ~halts (TM_from_str "1RB0RC_0RC1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5193_11 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD0RD_0RE1LA_1LF1RG_0LG---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5193_12 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD0RD_1LE0RG_1RG1LF_1RD0LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5193_13 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1LA_1LE---_0LF0LA_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_5193_14 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1RB_1LE0RC_1RC1LC_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
