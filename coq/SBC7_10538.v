(* SBC7_10538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_10538_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB0LE_1LF0RC_0LG1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00010110 d1=10010110 d1a=1 *)
Lemma sbc7_10538_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB0LF_0RD0RA_0LG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB0RF_0LD0LA_0RG0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0;0;1] (@nil Sym) [0;0;0;1;0;1;1;0] [1;0;0;1;0;1;1;0] [1;0;0;1;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB1LF_1LF0RA_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB1RF_1RF0LA_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB1LF_1LF0RC_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB1RF_1RF0LC_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB1LG_1LF0RA_1RA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB1RG_1RF0LA_1LA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB1LG_1LF0RC_1RA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB1RG_1RF0LC_1LA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LC0LB_1RF1RC_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LC0LD_1RF1RA_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10538_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LC0LD_1RF1RC_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10538_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1RA1LF_1LD0RA_1LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1LA1RF_1RD0LA_1RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10538_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE0RF_1RA0RF_0LB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10538_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE0RF_1RA1RG_0LB---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10538_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE0RF_1RA1RG_0LB---_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10538_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE0RF_1RA1RG_0LB---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10538_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE1LC_1LF0RB_0RA0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
