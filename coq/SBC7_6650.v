(* SBC7_6650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6650_00 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1RF1RA_0LA0RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_1LF1LA_0RA0LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6650_01 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0LA0RE_---1RA_0LA0RC_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0RA0LE_---1LA_0RA0LC_1RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6650_02 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0RB0RE_---1RA_0LA0RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0LB0LE_---1LA_0RA0LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6650_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1RD0RE_---1RA_0LA0RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1LD0LE_---1LA_0RA0LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6650_04 : ~halts (TM_from_str "1RB0RG_1LB1RC_1LF1RD_0RE1LE_1LA0RG_---0LD_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6650_05 : ~halts (TM_from_str "1RB0RG_1LB1RC_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_06 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_0LC1RC_0RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_07 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_0LC1RC_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_08 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_0LC1RC_0RA0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_09 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_0LC1RC_0RA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_10 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_1RD1RE_0RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6650_11 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0LE_0RD1RF_1RD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6650_12 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0LE_1RD1RE_0RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_6650_13 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0LE_1RD1RE_1RD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_6650_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0LE_1RD1RF_1RD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.
