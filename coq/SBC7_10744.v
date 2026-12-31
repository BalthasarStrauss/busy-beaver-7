(* SBC7_10744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10744_00 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RA_0LB0LE_1LB1LE_0RC0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10744_01 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RA_0RC0LE_1LB1LE_0RC0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10744_02 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10744_03 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RF_1LE0LD_1RB0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10744_04 : ~halts (TM_from_str "1RB1RB_1RC1RF_1RD1RD_0LE---_1LF0RF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10744_05 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD---_0LB1LE_1LF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10744_06 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD---_0LB1LE_1RF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10744_07 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD---_0RD1LE_1LF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10744_08 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD---_0RD1LE_1RF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10744_09 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD---_1RE1LD_1RA1LF_0LD0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10744_10 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD0RA_1RE1LD_1RA0LF_---0LD_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10744_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10744_12 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10744_13 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10744_14 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1LA_1LB0LE_1RA0RF_1LC---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
