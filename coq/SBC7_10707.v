(* SBC7_10707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10707_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RA_1LF0LE_1RG0LD_0LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LA_1RF0RE_1LG0RD_0RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10707_01 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD1RF_---0LE_1LG1LF_0RG0LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10707_02 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD1RF_---1RE_1LG1LF_0RG0LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10707_03 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB---_1RF1LE_0LB1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10707_04 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB---_1RF1LE_0LB1LE_1RF1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10707_05 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB1LC_1RE1LC_1RF1RG_1RE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10707_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB1LC_1RF1RE_0LC---_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10707_07 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LD---_1RG1LE_1LC0LF_0RA0RG_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10707_08 : ~halts (TM_from_str "1RB1RB_1RC0LD_0RD0RG_1LE0RB_0LF---_1LG0LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10707_09 : ~halts (TM_from_str "1RB1RB_1RC0LD_0RD0RG_1LE0RB_0LF0LD_1RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10707_10 : ~halts (TM_from_str "1RB1RB_1RC0LD_0RD1LF_1LD1RE_0RB0LC_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_0LD1RF_1RD1LE_0LB0RC_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10707_11 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LC_1RF1RB_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10707_12 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10707_13 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF0RC_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10707_14 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
