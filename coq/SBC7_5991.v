(* SBC7_5991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_5991_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA1LA_1LF0RA_---1RD_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA1RA_1RF0LA_---1LD_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5991_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LD1LC_0LE0LF_1RA1RA_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RD1RC_0RE0RF_1LA1LA_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5991_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LD1LC_1RA0LF_1RA1RA_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RD1RC_1LA0RF_1LA1LA_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5991_03 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5991_04 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5991_05 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5991_06 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_1LG0RF_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_1RG0LF_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5991_07 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_1RG0RF_1RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_1LG0LF_1LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5991_08 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_1RG0RF_1RA1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_1LG0LF_1LA1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_5991_09 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LG1LD_1RA0LF_1LF1RA_0LA0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RG1RD_1LA0RF_1RF1LA_0RA0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_5991_10 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RC1LA_1LF0RA_---1RD_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LC1RA_1RF0LA_---1LD_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5991_11 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LD_0LE1LC_1RE1RF_0RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5991_12 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LD_0LE1LC_1RE1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5991_13 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LD_0LE1LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5991_14 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE0LD_1RA0LB_1RF1LG_0RD0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
