(* SBC7_6920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_00 : ~halts (TM_from_str "1RB0RG_1RC1RC_0LD1RE_1RF1LC_---1LD_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_01 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0RA_0LE---_1LF0LC_1RG1LE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_02 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0RA_0LE---_1LF0LC_1RG1LE_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_03 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0RA_0LE---_1LF0LE_1RG1LE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_04 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0RA_0LE---_1LF0LE_1RG1LE_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6920_05 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RA_1LF0LE_0LC0LD_0RB0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0LA_1RF0RE_0RC0RD_0LB0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6920_06 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RA_1LF0LE_0LC0LD_0RB0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0LA_1RF0RE_0RC0RD_0LB0RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6920_07 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RD_1RA0LE_1LF0LE_1RG0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6920_08 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD1RE_---0LE_0RF1LF_1LA0RG_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6920_09 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD---_1LE1RE_0RA0LF_1LA1LE_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6920_10 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD---_1LE1RE_0RA0LF_1LA1RF_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6920_11 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LE_1LC0RF_1LC0LF_1RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6920_12 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LE_1LC1RF_0LF1LE_1RC1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6920_13 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LE_1LC1RF_1LC0LE_1LA---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6920_14 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
