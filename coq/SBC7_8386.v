(* SBC7_8386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8386_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LC0LE_1LA---_1RC1RC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_0LG---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_0LG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_0LG---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_0LG---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_1RC---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_1RC---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8386_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0RE0LD_1RD0LC_1RC---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011110 d1a=01111 *)
Lemma sbc7_8386_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_1RE0LE_1LC0LA_0LB1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LG_1LE0RE_1RC0RA_0RB1LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;1;0] [1;1;0;1;1;0] [0;1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_8386_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_0LG0RE_1RB0LF_1LG1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_0RG0LE_1LB0RF_1RG1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_8386_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_0LG0RE_1RB0LF_1RD0RA_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_0RG0LE_1LB0RF_1LD0LA_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8386_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_0LG1LE_1LA1RB_1LG0RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_0RG1RE_1RA1LB_1RG0LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_8386_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_1RF0RE_1RB0LF_1LG0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_1LF0LE_1LB0RF_1RG0LA_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8386_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LA_1RF0LE_1LB1RB_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8386_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LA_1RF0LE_1LB1RB_1LG0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
