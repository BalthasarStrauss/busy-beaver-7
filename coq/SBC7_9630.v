(* SBC7_9630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9630_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LG_1LE0RE_0LB1LC_0LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RG_1RE0LE_0RB1RC_0RC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9630_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1LD1RC_0LB---_0LG0RD_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0LA_1RD1LC_0RB---_0RG0LD_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD1LD_1RE1RG_0LC0LB_1RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_9630_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD1RC_1LE0RB_0LF---_1RG1LG_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_04 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LE_0LF0LA_0LA1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_---0LA_0LA0RC_1RE0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_06 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_---0LA_0LA1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_---0RA_0LA0RC_1RE0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_1RB0LA_0LA1RD_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9630_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_1RB0LA_0RE0LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9630_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LF_1RF0LA_0RE0LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9630_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_---0LA_0LF0LC_1RB1RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9630_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RD_0LB1RE_0RC0LD_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9630_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RB_1RC0LA_1LF0LG_1LC0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LB_1LC0RA_1RF0RG_1RC0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9630_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RD_0RF1LA_0LF0LG_1RC0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LD_0LF1RA_0RF0RG_1LC0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
