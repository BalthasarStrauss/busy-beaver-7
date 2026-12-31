(* SBC7_11112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11112_00 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0RD_1RF1LC_1LD0RA_1RA0RF_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_01 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RE1RD_0LE1RF_0RA---_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_02 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RE1RD_0RA0RF_0LD---_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_03 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RE1RD_0RA1RF_0RA---_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_04 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RF0RE_1LD---_0RA1RF_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_05 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RF1RE_1LF---_0RA1RF_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_06 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RF1RE_1RF---_0RA0LD_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11112_07 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LB_1RF1RE_1RF---_0RA1RF_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11112_08 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LD0RA_0RC0LE_0LF---_1LB1RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1RD0LA_0LC0RE_0RF---_1RB1LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11112_09 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LD0RA_0RC1RE_1LF1RE_1LB1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1RD0LA_0LC1LE_1RF1LE_1RB1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_11112_10 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LD0RA_1RA1LE_0LF1LB_1LA0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11112_11 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LE0LD_1LB0RA_1LF1LF_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1RE0RD_1RB0LA_1RF1RF_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11112_12 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LE0LD_1LB0RA_1LF1RC_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1RE0RD_1RB0LA_1RF1LC_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11112_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0RA_1LE0LD_0LA1LF_1LB1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0LA_1RE0RD_0RA1RF_1RB1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11112_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0RA_1LE0LD_0LA1RF_1LB1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0LA_1RE0RD_0RA1LF_1RB1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
