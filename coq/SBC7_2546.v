(* SBC7_2546.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2546) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2546_00 : ~halts (TM_from_str "1RB0LD_0LC1RD_0LD1LC_1RA1RE_0RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2546_01 : ~halts (TM_from_str "1RB0LD_0LC1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2546_02 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA0RD_1RE0LF_1RC1RG_1LA1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2546_03 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA0RD_1RE1LF_1RC0RG_0RE0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2546_04 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LB0LD_1RE1LG_0RF0RC_0RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2546_05 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LD1RC_0RA1LE_0LD1LF_0LA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LD_1RD1LC_0LA1RE_0RD1RF_0RA0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2546_06 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF1RD_0LE0LG_1RF1LC_0RA1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LD_1RF1LD_0RE0RG_1LF1RC_0LA1RD_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2546_07 : ~halts (TM_from_str "1RB0LD_0LC1RE_---0LD_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2546_08 : ~halts (TM_from_str "1RB0LD_0LC1RE_---1LD_0LE1LD_1RA1RF_0LB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2546_09 : ~halts (TM_from_str "1RB0LD_0LC1RE_---1LD_0LE1LD_1RA1RF_1RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2546_10 : ~halts (TM_from_str "1RB0LD_0LC1RE_---1RD_1LA1LD_1RA1RF_1RG0RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2546_11 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LA1RC_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2546_12 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LD0RB_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2546_13 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LG1LD_0RB---_0RF0LA_1LC0RC_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LE_0RG1RD_0LB---_0LF0RA_1RC0LC_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2546_14 : ~halts (TM_from_str "1RB0LD_0LC1RE_0RA1LC_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
