(* SBC7_11783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11783_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0RD_0LE0LB_1RF1RA_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11783_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0RD_0LE0LB_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11783_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11783_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11783_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1RD_1RC0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_0LC0LC_1LF0RG_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_0RC0RC_1RF0LG_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_1RB0LC_1LF0RG_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_1LB0RC_1RF0LG_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_1RC0LC_1LF0RG_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_1LC0RC_1RF0LG_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11783_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_0LE0LC_1LF0RA_0RE---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_0RE0RC_1RF0LA_0LE---_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_11783_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA0LD_0LB0LB_0RF---_1RG0RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_11783_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA0LD_0LB0LB_0RF---_1RG1RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11783_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA0LD_0LB0LB_1RF---_1RG0LG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11783_14 : ~halts (TM_from_str "1RB1RE_1LC1RC_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
