(* SBC7_4903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4903_00 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD1RE_---0LE_0RF1LF_0LA0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4903_01 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD1RF_1LE0LD_0LA0LG_0LA1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD1LF_1RE0RD_0RA0RG_0RA1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4903_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1RD0LC_1RE0RB_1RF---_1LB1RD_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1LD0RC_1LE0LB_1LF---_1RB1LD_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4903_03 : ~halts (TM_from_str "1RB0RA_1RC1LG_1RD1RE_1LC1LF_1RA0LD_---1LE_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4903_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_0RD0RB_1RE1LF_1LF1RG_1LA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_4903_05 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LB_1LF0LE_0RD0LF_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0RB_1RF0RE_0LD0RF_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4903_06 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_4903_07 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1LD_1LE1LE_1LF0LE_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1RD_1RE1RE_1RF0RE_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_4903_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1LF_1LE0LD_1LA1LG_1LD1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1RF_1RE0RD_1RA1RG_1RD1RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_4903_09 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1LF_1LE0LD_1LA1LG_1LE1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1RF_1RE0RD_1RA1RG_1RE1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4903_10 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RB_1LF0LE_0RD0LF_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1LB_1RF0RE_0LD0RF_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_4903_11 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_0RD0LF_0LC0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_4903_12 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_0RD0LF_0LC1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4903_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_1LA0LF_0LC0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4903_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_1LG0LE_1LA0LF_0LC0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
