(* SBC7_3028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_00 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LF_1LE1LG_0LA1LE_---0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RF_1RE1RG_0RA1RE_---0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_01 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LF_1LE1LG_0LA1LE_---0RA_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RF_1RE1RG_0RA1RE_---0LA_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_02 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LF_1LE1LG_0LA1LE_---0RA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RF_1RE1RG_0RA1RE_---0LA_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_03 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LF_1LE1LG_0LA1LE_---0RA_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RF_1RE1RG_0RA1RE_---0LA_1LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_04 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LG_1LE1LF_0RD1LE_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RG_1RE1RF_0LD1RE_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_05 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD0LG_1LE1LF_0RD1LE_0LA1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_1LD0RG_1RE1RF_0LD1RE_0RA1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3028_06 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD1RF_1LD0LE_1RA1LE_0RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_3028_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LA1RA_0RG0RE_1LF---_0LA1RC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_3028_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RB_1LE0LG_1RG1LF_0RA1LA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3028_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RD_0RE0LA_1LF0RB_0LG---_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3028_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RE_1LE0LG_0LA1RF_---0RG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3028_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RF_1LA0LE_1RF0LB_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3028_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RF_1LA0LE_1RF0LB_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3028_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RF_1LA0LE_1RF0LB_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3028_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RG_1RE0LF_1LA0RB_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
