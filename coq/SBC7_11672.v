(* SBC7_11672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11672_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RF_1LD---_0RB0LE_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11672_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RF_1LD---_1LB0LC_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11672_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RF_1LD---_1LB0LE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11672_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA1LF_1LF---_0RB0RG_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11672_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA1LF_1LF---_0RB0RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11672_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA1LF_1LF---_0RF0RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11672_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA1LF_1LF0LC_0RF0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11672_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LA0LE_0LF---_1LB1LC_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RA0RE_0RF---_1RB1RC_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11672_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LA0RD_0LE1LF_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RA0LD_0RE1RF_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11672_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RC_0LE1LF_1RC1LB_1RA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LC_0RE1RF_1LC1RB_1LA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11672_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RF_0LE0RB_1RB0LB_0RD1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11672_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_1RE0LF_1LD0RA_1LD1LE_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11672_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_1RE0LF_1LD0RA_1LD1LF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11672_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11672_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RA_0LE---_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
