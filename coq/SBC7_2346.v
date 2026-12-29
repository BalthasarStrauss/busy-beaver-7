(* SBC7_2346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=010010 d1a=- *)
Lemma sbc7_2346_00 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD0RA_0LE1LF_1LF1LA_0LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0LD0LA_0RE1RF_1RF1RA_0RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_01 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LD_0LE0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2346_02 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LD_0LE0RA_1LF0LG_1RD0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_03 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_0RF---_1RD1LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_04 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_0RF---_1RD1LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_05 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA---_1RD1LG_0RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_06 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA0LG_1RD1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_07 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA0LG_1RD1LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_08 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA1LG_1RD1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_09 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LF_1LE0RA_1RA1LG_1RD1LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2346_10 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LG_1LE0RA_0RE1LF_1RA---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_2346_11 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RE_1LA0LD_0RF1LB_0LG1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LE_1RA0RD_0LF1RB_0RG1RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2346_12 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1LF_1LA1LE_0RG1LD_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1RF_1RA1RE_0LG1RD_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2346_13 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2346_14 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
