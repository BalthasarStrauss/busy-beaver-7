(* SBC7_5448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_00 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5448_01 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LF_1LE1LB_0LB1RG_0LE0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD0RF_1RE1RB_0RB1LG_0RE0LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_02 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LG_0LE0RG_1LF---_1RD1LA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5448_03 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD1LF_0LE1RC_0RF0LG_1LG0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD1RF_0RE1LC_0LF0RG_1RG0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_04 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD1LF_1LE1RC_0LB0RG_0LE0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD1RF_1RE1LC_0RB0LG_0RE0RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_05 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RG_1LB1RE_0RA0LF_---0LD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_5448_06 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RA_0LF1LE_1LC1RF_---0RG_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5448_07 : ~halts (TM_from_str "1RB0RC_1RC1LD_1RD---_0LE0RG_1LG1LF_1RF1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5448_08 : ~halts (TM_from_str "1RB0RC_1RC1LD_1RD1RG_0RE0LF_1LF---_1RB1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5448_09 : ~halts (TM_from_str "1RB0RC_1RC1LD_1RD1RG_1RE0LF_0LD---_1RB1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5448_10 : ~halts (TM_from_str "1RB0RC_1RC1LD_1RD1RG_1RE0LF_1LD---_1RB1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_11 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LA0RE_1RA0RF_1RD0LG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_12 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LE1LG_0LB1RF_0RA0LG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_13 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LE1RF_0LB0RF_0RA0LG_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5448_14 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LE1RF_0LB0RF_0RA0LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
