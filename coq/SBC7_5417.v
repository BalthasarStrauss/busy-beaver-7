(* SBC7_5417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1RE_0LF1LC_0RC1LA_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1LE_0RF1RC_0LC1RA_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5417_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD0RE_1LB0LD_1RF1LA_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5417_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD1LG_1LE0RB_1LF0LE_1RA0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5417_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD1LG_1LE0RB_1RA0LF_1LE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5417_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD1LG_1LE0RB_1RF0LE_1LD0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5417_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD1RG_0LE---_0LF1LE_1RB1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5417_06 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD0LG_1RF0LE_0RA1LD_1RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_5417_07 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD0RF_1LA1RE_1LB0LE_1RG---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5417_08 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD1LE_1RF0LE_1RG1LD_1RA1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5417_09 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD1RA_1LA0RE_0LF0LD_1LG---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_0RD1LA_1RA0LE_0RF0RD_1RG---_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_10 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD---_0LE1RF_0RF0LG_1LG0RA_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD---_0LE1RF_0RF0LG_1LG0RA_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_12 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD---_0LE1RG_1RF1LE_1LG0LG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD---_1LA0RE_1RA1LF_1RD0LG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5417_14 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD---_1LA0RE_1RA1LF_1RD1LG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
