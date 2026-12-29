(* SBC7_039.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 39) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_039_00 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_039_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LA0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_039_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1LC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_039_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_039_04 : ~halts (TM_from_str "1RB0LB_1LB1RC_---1LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_039_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1RC_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_039_06 : ~halts (TM_from_str "1RB0LB_1LC---_0RF1LD_0LE1LD_1RE1RF_0RA0RG_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_039_07 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RA_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_039_08 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0LD_1LA---_0RF1RE_0LG1RF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0RD_1RA---_0LF1LE_0RG1LF_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_039_09 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF1RD_0RC0RE_1LC0RG_0LA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_039_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_1RG0RF_0LE0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_039_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1RG0RF_1LB1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1LG0LF_1RB1LB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_039_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1LA0RF_1RD---_1RG0RE_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_039_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA1RG_1RB1LF_0LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA1LG_1LB1RF_0RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_039_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA1RC_0RA---_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
