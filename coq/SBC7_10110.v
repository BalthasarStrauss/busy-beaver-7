(* SBC7_10110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10110_00 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD1RC_1LE0RB_0LA---_1LC0LG_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10110_01 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD1RE_1LB0LD_1LA0RB_---1RC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_1RD1LE_1RB0RD_1RA0LB_---1LC_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_10110_02 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RA_1RE---_0LA0RE_1LE0LA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0LA_1LE---_0RA0LE_1RE0RA_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10110_03 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RG_1RB0LE_1LA1LC_---1RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10110_04 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_---1RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10110_05 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_---1RD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10110_06 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_---1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10110_07 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10110_08 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_0LA1LE_---1LF_0LC0LG_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LA_0RA1RE_---1RF_0RC0RG_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10110_09 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LE_1LC1RA_1LD0LC_1RD0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RE_1RC1LA_1RD0RC_1LD0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10110_10 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0RG_1LE0RB_0LA0LD_0RE0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10110_11 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0RG_1LE0RB_0LA0LD_1RA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10110_12 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RF_1RE0RG_0LA0LA_1LE1RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10110_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD1LC_1LE1RG_0LB0LA_---0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10110_14 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD1RC_0LE1RG_---1RF_0LA1LG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
