(* SBC7_6405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6405_00 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RG_1LE0LD_1RF1LE_1RF1RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6405_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1LE_1RE0LC_1LB0RA_0RG1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1RE_1LE0RC_1RB0LA_0LG1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6405_02 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1LE_1RG0LC_1LB0RA_0RD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1RE_1LG0RC_1RB0LA_0LD1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6405_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD0LD_1LE1RA_1LC1LC_1LG0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6405_04 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD0LD_1LE1RA_1LC1LC_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_06 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG1LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6405_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0RA_1LE1LA_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_0LD0LA_1RE1RA_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0RF_1LE1RG_0LB0RC_0LD---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LA---_1RG0LF_0RG1RA_0LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LA---_1RG0LF_0RG1RA_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6405_11 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LA---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6405_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LG---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6405_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0RG---_0LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6405_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0RG---_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
