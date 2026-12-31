(* SBC7_11900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_11900_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB1RG_1RD1LB_---1LE_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_11900_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB1RG_1RD1LB_---1LE_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11900_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_1LA0LF_1LC0RC_0LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA0LD_1RA0RF_1RC0LC_0RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11900_03 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_1LA0RF_1LD0RC_---0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA0LD_1RA0LF_1RD0LC_---0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11900_04 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD0RB_0LE1LF_1RA---_0RG0LA_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11900_05 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD0RB_0LE1LF_1RA---_0RG0LA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_11900_06 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1LC_1LA0LB_1RB1RD_1RG1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;0;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11900_07 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1LC_1LA0LB_1RB1RD_1RG1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [1;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11900_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1LC_1LA0LB_1RB1RD_1RG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [1;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11900_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0LA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11900_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0LA_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11900_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_1LA0RG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11900_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LE0LD_1LA0RF_1LD0RD_0RE0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RE0RD_1RA0LF_1RD0LD_0LE0RG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1101 *)
Lemma sbc7_11900_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LF1LD_1LA1RA_1RD1RA_1LF0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11900_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LF1RD_1RE0LE_0RC1LG_0LD---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
