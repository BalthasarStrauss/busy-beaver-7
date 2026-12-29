(* SBC7_7398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7398_00 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LF_1RE1LD_1RB0RC_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RF_1LE1RD_1LB0LC_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_7398_01 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RD_0LE0RG_1RA1LC_---1RE_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7398_02 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RF_1LE1LB_1RB0LB_---1RG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LF_1RE1RB_1LB0RB_---1LG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7398_03 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RF_1LE1LB_1RB0LB_---1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LF_1RE1RB_1LB0RB_---1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7398_04 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RF_1LE1LB_1RB0LB_---1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LF_1RE1RB_1LB0RB_---1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7398_05 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RD_1LE1LB_1RB0LB_---1RG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD1LD_1RE1RB_1LB0RB_---1LG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7398_06 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RG_0LE---_1RF0LF_0RC0LF_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7398_07 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RG_0LE---_1RF0LF_0RC1LD_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7398_08 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RG_0LE---_1RF0LF_0RC1LD_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7398_09 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RG_0LE---_1RF0LF_0RC1RD_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7398_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RG_0LE---_1RF0LF_0RC1RD_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7398_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LB_1RF0RE_0RD0RG_1LC0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_7398_12 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LD_1LF0RE_0RD0RC_1LB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RD_1RF0LE_0LD0LC_1RB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7398_13 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD---_1RD1LE_1LB1RF_0RE0LB_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD---_1LD1RE_1RB1LF_0LE0RB_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7398_14 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD---_1RD1LE_1LB1RF_0RE0LB_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD---_1LD1RE_1RB1LF_0LE0RB_1LF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.
