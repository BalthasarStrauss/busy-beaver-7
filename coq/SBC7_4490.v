(* SBC7_4490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4490_00 : ~halts (TM_from_str "1RB0LG_1LC1LG_---1RD_1RF0LE_0LA0RD_1LA1RB_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_---1LD_1LF0RE_0RA0LD_1RA1LB_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4490_01 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LA0LD_1LE1LC_1LF1RA_0RE---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0RA0RD_1RE1RC_1RF1LA_0LE---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4490_02 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LA0LD_1LE1LC_1LF1RA_1RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0RA0RD_1RE1RC_1RF1LA_1LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4490_03 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LF1RD_0LA0RE_1LC1RE_1LD1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_1RF1LD_0RA0LE_1RC1LE_1RD1RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4490_04 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RF0LD_0LE0LE_1LB---_0RA0RF_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_1LF0RD_0RE0RE_1RB---_0LA0LF_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4490_05 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RF0LD_0LE0RA_1LB---_0RA0RF_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_1LF0RD_0RE0LA_1RB---_0LA0LF_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4490_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0LD_1LA1LE_---0LF_0RG0LC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0RD_1RA1RE_---0RF_0LG0RC_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4490_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0LD_1LA1LE_1LB0LF_0RE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0RD_1RA1RE_1RB0RF_0LE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4490_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4490_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4490_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4490_11 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE1RD_---0RB_1LD1LF_0LA1LG_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE1LD_---0LB_1RD1RF_0RA1RG_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4490_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF0LD_1RA1LE_---1LF_1LA0RA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF0RD_1LA1RE_---1RF_1RA0LA_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4490_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0RD_0LF1LE_0RC---_1RE1LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0LD_0RF1RE_0LC---_1LE1RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4490_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1RC_1LF1LE_1LD0LD_1LA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD1LC_1RF1RE_1RD0RD_1RA1LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
