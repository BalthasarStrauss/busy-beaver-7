(* SBC7_10072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10072_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA1RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10072_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LB0RG_1LB0LE_1RD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10072_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LB0RG_1LB0LE_1RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10072_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LE0RG_1LB0LE_1RD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10072_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LE0RG_1LB0LE_1RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10072_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RC0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10072_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1LB_0RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10072_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10072_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10072_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1LC_1LE1RG_1RD0LA_---0RB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10072_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RF_1LB0RG_1LB0LE_0LF0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10072_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RG_1LB1RF_0LA1LB_0RC0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10072_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_0LE1LG_1LA---_1LG1LB_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_0RE1RG_1RA---_1RG1RB_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10072_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1LE0RA_0LF---_0RG0LA_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_10072_14 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1LE0RB_1LA0LG_0LD1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_1RE0LB_1RA0RG_0RD1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.
