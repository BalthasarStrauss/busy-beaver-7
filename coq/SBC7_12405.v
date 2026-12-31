(* SBC7_12405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12405_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1LB_0RB0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1RB_0LB0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12405_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1LB_0RD0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1RB_0LD0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12405_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1LB_1LC0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1RB_1RC0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=1 *)
Lemma sbc7_12405_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1LB_1LC0LE_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1RB_1RC0RE_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12405_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1RG_0RB0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1LG_0LB0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_12405_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF0LD_1LE1RG_1LC0LB_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF0RD_1RE1LG_1RC0RB_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12405_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RF1LD_1LE1LG_0RE0LB_---1RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LF1RD_1RE1RG_0LE0RB_---1LD_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12405_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RG1LD_1LE1LF_0RD0LB_0LC---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LG1RD_1RE1RF_0LD0RB_0RC---_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12405_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RG1LD_1LE1LG_0LF0LB_1LB---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LG1RD_1RE1RG_0RF0RB_1RB---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12405_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RG1LD_1LE1LG_1LF0LB_1RE---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LG1RD_1RE1RG_1RF0RB_1LE---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12405_10 : ~halts (TM_from_str "1RB1RG_1LC1LC_---1LD_0LE0LB_1RF0LA_0RA0RF_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12405_11 : ~halts (TM_from_str "1RB1RG_1LC1LC_---1LD_0LE1LG_1RF0LA_0RA0RF_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12405_12 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0RD_1RE0LB_1RF---_0RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12405_13 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0RD_1RE0LB_1RF---_0RA0LG_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12405_14 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0RD_1RE0LB_1RF---_0RA0LG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.
