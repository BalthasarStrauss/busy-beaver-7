(* SBC7_1653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1653_00 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC0RE_1LA0RG_1RC0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1653_01 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC0RE_1LA0RG_1RC0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1653_02 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC0RE_1LC0RG_1RC0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1653_03 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC0RE_1LC0RG_1RC0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_1653_04 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC1RE_1LF0RG_1RC0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_1653_05 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RB1RD_0RC1RE_1LF1RG_1RC0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1653_06 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LD1LC_1RD1RE_0RA0RF_1LG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1653_07 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LD1LC_1RE1RF_1RD---_0RA0RG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1653_08 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LE1RD_0RF0RB_0RA1LF_1LE0RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_1653_09 : ~halts (TM_from_str "1RB0LB_1LC1LG_0RF0LD_1LE1RC_0LC1LA_1RB0LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_0LF0RD_1RE1LC_0RC1RA_1LB0RE_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1653_10 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LC_1RE1LA_1LC1RF_1LE0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RC_1LE1RA_1RC1LF_1RE0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1653_11 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_---0RE_1RF1RA_0RG0RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1653_12 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_---0RE_1RF1RA_1RG0RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1653_13 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE0LD_1RE1LA_1RF0RE_1LC0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1653_14 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RF0LD_1LE0RC_0LC1LB_0RD0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LF0RD_1RE0LC_0RC1RB_0LD0LA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
