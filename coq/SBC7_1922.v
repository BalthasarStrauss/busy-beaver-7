(* SBC7_1922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=010010 d1a=01 *)
Lemma sbc7_1922_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LC_1LE1RG_0LF0RA_0LA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1922_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LC_1RE0LF_1LC1RA_0LG---_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1922_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LC_1RE0LF_1LD1RA_0LG---_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LB1RA_1LF---_0RG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LB1RA_1LF0LA_1RG0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LB1RA_1LF0LG_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_06 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LB1RA_1LF0LG_1RE0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LE1RA_1LF---_0RG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LE1RA_1LF0LA_1RG0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LE1RA_1LF0LG_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1922_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1LE_1LE1RA_1LF0LG_1RE0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1922_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1RG_1RE1RC_0LF0RB_0LA1LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1922_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LB0LD_1LE---_1LA1LD_1RD0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RB0RD_1RE---_1RA1RD_1LD0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1922_13 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD---_1LE1RG_1LG0RF_1RE0RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD---_1RE1LG_1RG0LF_1LE0LF_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1922_14 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LB_0RA0LE_1LA0RA_1RG---_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
