(* SBC7_846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_846_00 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF---_0RD0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_846_01 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF---_0RD0RG_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_846_02 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF0RA_0RD1LB_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_846_03 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF0RD_1LB0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_846_04 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF0RD_1LB0RG_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_846_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1RF1RC_0RD0LE_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_846_06 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1LD_1RE0LG_1LF0RE_1RB0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA1RD_1LE0RG_1RF0LE_1LB0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_846_07 : ~halts (TM_from_str "1RB---_1LC1RE_0RB0LD_0LE1LF_0RF0LB_1RG0LA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LB0RD_0RE1RF_0LF0RB_1LG0RA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_846_08 : ~halts (TM_from_str "1RB---_1LC1RE_0RB1RD_1RG0LB_1LF0RG_1LA0LD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_846_09 : ~halts (TM_from_str "1RB---_1LC1RE_0RC0LD_0RE1RC_0LF0RA_1LG0RD_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_846_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RC1LD_1RE0LG_1LF0RE_1RB0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LC1RD_1LE0RG_1RF0LE_1LB0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_846_11 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LD_1RA1LF_0RB0RG_0LD1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_846_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1LE0RC_1RF0LG_1RD1RE_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_846_13 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1RE0LG_0LF1RA_1LD0RC_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_846_14 : ~halts (TM_from_str "1RB---_1LC1RE_0RF1LD_1RE0LG_1LF0RE_1RB0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LF1RD_1LE0RG_1RF0LE_1LB0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
