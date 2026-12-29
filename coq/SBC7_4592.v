(* SBC7_4592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_4592_00 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RE1RD_1LE---_0RA0LF_1LB0LD_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4592_01 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RE1RD_1LE---_0RA0LF_1LB0LG_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_4592_02 : ~halts (TM_from_str "1RB0RA_0LC1LA_1RD0RC_0RE0RG_1LD0LF_1LG---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4592_03 : ~halts (TM_from_str "1RB0RA_0LC1LC_0LG0RD_1LE1RA_0LF---_1RA1LC_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RC_0RG0LD_1RE1LA_0RF---_1LA1RC_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4592_04 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LD1LC_1RB0LB_0RA1RF_1RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RE_1RD1RC_1LB0RB_0LA1LF_1LG0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4592_05 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LF0RD_1RE0LA_1RC0RG_0RB0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_4592_06 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LG0LD_1RE0LF_0RF1LC_0RB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RE_1RG0RD_1LE0RF_0LF1RC_0LB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4592_07 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE0RD_1LB0RG_1LF---_1RD1RC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4592_08 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LA0LD_1LE1LC_1RC0RG_1RE1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4592_09 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LC_1RE0LB_1RG0RF_0RA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RF_1RD1RC_1LE0RB_1LG0LF_0LA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4592_10 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF0RD_1LE0RF_0LB---_0RG1RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4592_11 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF0RD_1LE0RG_0LB---_0RG0RD_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4592_12 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4592_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1RC_0RG0LE_1LA1LF_---0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1LA_1RD1LC_0LG0RE_1RA1RF_---0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_4592_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE0RD_1RC---_1LG0LF_1LE0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A A (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.
