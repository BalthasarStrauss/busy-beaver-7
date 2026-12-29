(* SBC7_4951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4951_05 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4951_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RE1LD_1LB0LG_1RB---_0RA0RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4951_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RF1LD_1LE1LF_0LC0RC_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LF1RD_1RE1RF_0RC0LC_0LA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4951_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RF1LD_1LE1LF_0LC1LE_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LF1RD_1RE1RF_0RC1RE_0LA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4951_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RG0LD_0LE1LD_1RA1RF_1RC0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4951_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RG0LD_1RE0LF_1LF0RG_0RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4951_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RG0LD_1RE1RE_1LF0RG_0RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4951_12 : ~halts (TM_from_str "1RB0RB_0LC1RG_---1LD_0RE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4951_13 : ~halts (TM_from_str "1RB0RB_0LC1RG_---1RD_1LE0LB_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4951_14 : ~halts (TM_from_str "1RB0RB_0LC1RG_---1RD_1LE0LD_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
