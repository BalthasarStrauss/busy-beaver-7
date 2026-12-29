(* SBC7_6634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6634_00 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0RA_0LE1LG_0RA1LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD0LA_0RE1RG_0LA1RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6634_01 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0RA_0LE1LG_1LB0LF_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD0LA_0RE1RG_1RB0RF_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_6634_02 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0RA_1LE1LG_0RC1LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD0LA_1RE1RG_0LC1RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6634_03 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD1RA_1RE0LB_0RC1LF_---0RB_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6634_04 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD---_1LE0LB_1RF0LD_1RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6634_05 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD---_1LE0RB_1RB1LF_1RD0LF_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6634_06 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD---_1LE0RB_1RB1LF_1RD0LF_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6634_07 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE---_0LA1LB_1RG0RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100001 d1=111001 d1a=111 *)
Lemma sbc7_6634_08 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LB0LD_1LE1LF_1RB1RD_---1LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;1;1;0;0;1] [1;1;0;1;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_6634_09 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RB_0LE1RE_1RE0LF_1LG1LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6634_10 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_0LE0LC_0LF0RD_1RG1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6634_11 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_0LE1RA_0LF0RD_1RG0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6634_12 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_0LB1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6634_13 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LD1LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6634_14 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LD1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
