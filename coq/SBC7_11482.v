(* SBC7_11482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11482_00 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LA1LE_1LC0RB_1LF0RB_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_0RA1RE_1RC0LB_1RF0LB_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_11482_01 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LD---_1RF0LE_0RE1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11482_02 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LD---_1RF0LE_0RF1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11482_03 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LD---_1RF0LE_1LD1LF_0LG0RA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11482_04 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LD---_1RF0LE_1LD1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11482_05 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LD---_1RG1LE_0RA0LF_0LD1LA_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11482_06 : ~halts (TM_from_str "1RB1RD_1RC1RD_0RD0RA_1LE0RC_1LF1RF_0LA1LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11482_07 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LA1RE_1RG1LE_0RB0LF_1LC1LA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_11482_08 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0LG_1RF0LE_0RE1LF_0LC0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11482_09 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0LG_1RF0LE_0RF1LF_0LC0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11482_10 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RF_1RB0LE_1LG1LC_0RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11482_11 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RF_1RB0LE_1LG1LC_0RD0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11482_12 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RG_1RF0LE_0RF1LF_0LC0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11482_13 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RG_1RF0LE_1LD1LF_0LC0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11482_14 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_0RE0LC_0LF0RA_0LG---_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
