(* SBC7_6203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6203_00 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RA_0LE0RG_0RF0LB_0LA---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6203_01 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RA_0LE0RG_1RF0LB_0LA---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6203_02 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RC_1LE0RE_1RA0LC_1LG0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6203_03 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE0RB_1RA0LC_---1LA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6203_04 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_6203_05 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RG_1LE---_1LF0LD_1RB0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LG_1RE---_1RF0RD_1LB0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6203_06 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_0LE0RA_1LA1LE_0LD1LF_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD---_0RE0LA_1RA1RE_0RD1RF_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6203_07 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LB_0LE---_1LA0LE_0RB1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6203_08 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE---_1RG1LF_0LG0LE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6203_09 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE1RF_1LC1LE_---1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6203_10 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LD_1LC1LE_1RF1LE_1RC1RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6203_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_0LE---_1LA0LE_0RB1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6203_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_0LE---_1LA1LB_0RB1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6203_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_1RE0LD_1LF---_0LG1LG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_6203_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_1RE0RA_1RF1LB_0LG---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
