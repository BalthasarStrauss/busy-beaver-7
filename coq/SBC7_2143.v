(* SBC7_2143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2143_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_0RE0RD_1LD1RA_0LC0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2143_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_0RE0RF_1LB1LE_1LC1RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RG_0LE0LF_1RB1RE_1RC1LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2143_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_0RE0RF_1LB1LE_1LC1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RG_0LE0LF_1RB1RE_1RC1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2143_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RB_1RB---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2143_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RB_1RB---_1RA0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2143_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RD_1RB---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2143_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RD_1RB---_1RA0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2143_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RG_1RB---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2143_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1LE0RG_1RB---_1RA0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_2143_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RC_1LE1LB_0LB---_0LA1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LC_1RE1RB_0RB---_0RA1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2143_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RC_1LE1LB_0LB---_1LC1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LC_1RE1RB_0RB---_1RC1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2143_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RC_1LE1LB_0LB---_1LC1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LC_1RE1RB_0RB---_1RC1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2143_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_0RE1LF_1LA0RC_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_0LE1RF_1RA0LC_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2143_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_0RE1LF_1LA0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_0LE1RF_1RA0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2143_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_1LE0LB_0RB---_1RG0LE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_1RE0RB_0LB---_1LG0RE_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
