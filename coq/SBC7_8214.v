(* SBC7_8214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8214_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LB0RD_1LE1RB_0LF0RG_0LA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RB0LD_1RE1LB_0RF0LG_0RA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8214_01 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LB0RD_1LE1RB_0LF1RG_0LA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RB0LD_1RE1LB_0RF1LG_0RA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_8214_02 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_---0LE_1LF0LG_0LA0RC_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_---0RE_1RF0RG_0RA0LC_1LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_8214_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_---1LE_0LF0LG_1LA0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_---1RE_0RF0RG_1RA0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_8214_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_---1LE_0LF0LG_1LA0RA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_---1RE_0RF0RG_1RA0LA_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8214_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RG_0LE0RA_1LF0LE_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LG_0RE0LA_1RF0RE_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8214_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RG_1RA0LE_1LF0LE_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LG_1LA0RE_1RF0RE_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_8214_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LG_0LF---_1RD0RB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8214_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LG_0LF---_1RD0RB_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8214_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LG_0LF---_1RD0RB_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8214_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LG_0LF---_1RD0RB_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8214_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LG_0LF---_1RD0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8214_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RB_0LF---_0RB0LG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8214_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RB_0LF---_0RB0LG_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8214_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RB_0LF---_0RB0LG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
