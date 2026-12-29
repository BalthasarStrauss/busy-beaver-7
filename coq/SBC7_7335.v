(* SBC7_7335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7335_00 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RE_0LB0LA_1RF1RG_0LE0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7335_01 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RD_1LE0RF_1LB0LF_1RC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0LD_1RE0LF_1RB0RF_1LC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7335_02 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RD_1LE1RF_1LB0LE_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RE_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7335_03 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RD_1LE1RF_1LB0LG_0LF0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7335_04 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RD_1LE1RF_1LB0LG_0LF0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7335_05 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RD_1LE1RF_1LB0LG_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7335_06 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA1RF_0LE0LF_0RA1RE_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7335_07 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA1RF_0LE1LC_0RA1RE_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7335_08 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RE_1LB0LD_1RF0LC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7335_09 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RE_1LB0LD_1RF0LD_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7335_10 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_7335_11 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RD_0RE1LE_0LA1RF_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_7335_12 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RE_0LA1LD_0RF0LA_1RC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_7335_13 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RE_0LA1LD_0RF0RB_1RC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_7335_14 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_---1LE_0LA1RG_0RE0LA_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
