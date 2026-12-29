(* SBC7_6000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6000_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LB_1LB1RA_1RF1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LA0RB_1RB1LA_1LF1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6000_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RA0LC_1RF1RD_---0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6000_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LD_0LE0LG_1RA0LC_1LD0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RD_0RE0RG_1LA0RC_1RD0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6000_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LE1LD_0RA0LE_1RA0LC_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RE1RD_0LA0RE_1LA0RC_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6000_04 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LE1LD_1RA0LE_1RA0LC_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RE1RD_1LA0RE_1LA0RC_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_06 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LB_0LG0RF_1RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RB_0RG0LF_1LA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_07 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LB_1LG0RF_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RB_1RG0LF_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_08 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LB_1RG0RF_1RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RB_1LG0LF_1LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_09 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LD_0LG0RF_1RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RD_0RG0LF_1LA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_10 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LG_0LB0RF_1RA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RG_0RB0LF_1LA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LG_0LB0RF_1RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RG_0RB0LF_1LA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6000_12 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LG_0LG0RF_1RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RG_0RG0LF_1LA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6000_13 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LC0LG_1RF---_1RC0RA_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_6000_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RB0LD_1LE1LB_1RC0RG_0LB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LB0RD_1RE1RB_1LC0LG_0RB0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
