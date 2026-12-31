(* SBC7_9952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9952_00 : ~halts (TM_from_str "1RB1LF_1LC0LF_---1RD_0RE0LC_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=110111 d1a=- *)
Lemma sbc7_9952_01 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD0LB_0RE1LG_0RA0RG_1RD---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_0RD0RB_0LE1RG_0LA0LG_1LD---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9952_02 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD0RD_1RA0LE_0RB0LA_---0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9952_03 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD0RD_1RA0LE_0RB0LE_---0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9952_04 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD0RD_1RA0LE_0RB1RC_---0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9952_05 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LE0RD_0RB0LD_1RA0LD_---0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9952_06 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RE1RD_---0RE_1LF1RA_0LA0RG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9952_07 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RA0LD_1RE0LA_1RB---_0RD0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_9952_08 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE0LD_1LB0RC_0LF0RA_0RD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LE0RD_1RB0LC_0RF0LA_0LD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_9952_09 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE0LD_1LB0RC_0LG0RA_0RD---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LE0RD_1RB0LC_0RG0LA_0LD---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9952_10 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE1LD_0LB1RG_0RA0RE_0RD0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9952_11 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE1LD_0LB1RG_0RA0RE_0RD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9952_12 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE1LD_0LB1RG_0RA0RE_0RD1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_9952_13 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RF0LD_1LE1LE_0LB---_1LB0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LF0RD_1RE1RE_0RB---_1RB0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9952_14 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_0RF1RD_1LD1LB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_0LF1LD_1RD1RB_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
