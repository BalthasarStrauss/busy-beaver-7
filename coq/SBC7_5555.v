(* SBC7_5555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5555_00 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD---_0LE0RG_1RC1LF_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5555_01 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD---_1RB1RG_1RF1LE_1RD1LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5555_02 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0RG_1RB0RB_1LC1LF_1RC1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5555_03 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1LF_1LB0RF_0LD0RG_1RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5555_04 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1LF_1LB0RF_0LD1LD_1RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5555_05 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RA_1LE0RF_1RG0RF_0RB0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5555_06 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RG_0LE---_1LF1LF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5555_07 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RG_0LE---_1LF1RE_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5555_08 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RG_0LE---_1LF1RF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5555_09 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RG_0LE---_1RD1LF_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5555_10 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD---_0LB1RG_1RC1LF_0LE1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_5555_11 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD---_0RE0RC_1LF0LG_0LB1LG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5555_12 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD---_1LE1RF_1LF1LF_0LG0RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD---_1RE1LF_1RF1RF_0RG0LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5555_13 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1LF_0RE1LG_1LB1RC_0LC0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5555_14 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1LF_1LB0RF_0LD1LD_1RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
