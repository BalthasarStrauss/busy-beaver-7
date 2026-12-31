(* SBC7_11807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11807_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF0RG_0RB0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11807_01 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RE_0LA1LD_1RB0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11807_02 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LD---_0LE1LE_1RF1RB_0RG1LB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11807_03 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LD---_1LF0LE_0RG1RD_1RG0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11807_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LD1LE_1RG1LC_0RF---_0LD0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11807_05 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LD1LE_1RG1LC_0RF---_0LD0RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11807_06 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB---_1LG0RE_1RF0RB_1RD0LA_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11807_07 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB---_1LG0RE_1RF0RB_1RD1RF_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11807_08 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RA_1RE0LC_1RF0RG_1LB1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11807_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RE_0LC0LD_1RF---_1LG1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11807_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RE_1LC0LD_0RF0RF_1RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_11807_11 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RE_1LC1RC_---0RF_1RE0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11807_12 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RG_0LC0LE_1LF0RA_1RA1LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11807_13 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LA_1LF0RB_1RC0RE_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB1RA_1RF0LB_1LC0LE_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11807_14 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RA_1LB1LD_1RF0RF_0LG0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
