(* SBC7_4187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_0RA1LE_1LA0LE_1LE1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_0LA1RE_1RA0RE_1RE1LG_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1LA0RE_0LF1LC_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1RA0LE_0RF1RC_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4187_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1LD0RE_1LF1RB_1LG1RD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1RD0LE_1RF1LB_1RG1LD_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1LE0RC_1LA0LE_1LE1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1RE0LC_1RA0RE_1RE1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1LE1RD_0LE0RA_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1RE1LD_0RE0LA_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_05 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0LG_0RA1LE_1LA0LE_1LE0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD0RG_0LA1RE_1RA0RE_1RE0LC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4187_06 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4187_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4187_08 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4187_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LB_1LA0RE_1RD---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1RB_1RA0LE_1LD---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4187_10 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LE_1RF1LC_0LB0RB_0RA0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4187_11 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LG_---1RE_1RF1LE_1LC1RB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4187_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LG_---1RE_1RF1LE_1LC1RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4187_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LG_---1RE_1RF1LE_1LC1RB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4187_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LG_0RA1LE_1LA0LE_1LE0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1RG_0LA1RE_1RA0RE_1RE0LC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
