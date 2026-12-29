(* SBC7_6371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_00 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_01 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RF0LE_0RB1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_02 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RF0LE_0RB1RC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_03 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1LA_1RF0LE_0RB1RC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_04 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RC_1RF0LE_0RB1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_05 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RC_1RF0LE_0RB1RC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_06 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RD_1RF0LE_0RB1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_07 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RD_1RF0LE_0RB1RC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6371_08 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RD_1RF1LE_0LF0LC_0RA0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6371_09 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE0LD_1RA0LE_1LF1LC_0RB0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6371_10 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE1RB_1RC1RG_0LD0LA_1LC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6371_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LF0RD_0RB0LE_0LC1LG_1RD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0RF0LD_0LB0RE_0RC1RG_1LD1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6371_12 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LF1LA_1RE1RD_0RF0RG_1RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6371_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LF1LA_1RE1RD_0RF0RG_1RA0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_6371_14 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG0LD_1RA0LE_1LD1LC_0RB---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
