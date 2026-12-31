(* SBC7_11845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11845_00 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RB_0RF0RA_1LC0RB_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0LB_0LF0LA_1RC0LB_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11845_01 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RB_0RF0RA_1LE0RB_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0LB_0LF0LA_1RE0LB_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11845_02 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RB_0RF0RA_1LF0RB_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0LB_0LF0LA_1RF0LB_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11845_03 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1RG_1RA1LC_0RF1RG_---0LD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11845_04 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1RG_1RA1LC_1RF1RG_---1RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_11845_05 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD---_1LF1LA_0RG0LB_1RF1RG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_11845_06 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD---_1LF1LA_0RG0LB_1RG1RG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11845_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD1RE_1RF1LC_0RG0LD_0RA---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_11845_08 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB---_0LF1LE_0LF1RF_1RG0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11845_09 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB---_0LF1LE_0RB1RF_1RG0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_11845_10 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB---_0RD1LE_0LF1RF_1RG0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11845_11 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD---_0LE0RF_1RG1LD_0RG0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11845_12 : ~halts (TM_from_str "1RB1RE_1RC1LE_0LD---_1RF1LA_0RG0LD_0RA1RD_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11845_13 : ~halts (TM_from_str "1RB1RE_1RC1LE_0LD---_1RF1LA_1RG0LD_0RA0RF_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11845_14 : ~halts (TM_from_str "1RB1RE_1RC1LE_0LD0RA_0RG0LB_1LB1RF_1RB0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1] 15000%N. Qed.
