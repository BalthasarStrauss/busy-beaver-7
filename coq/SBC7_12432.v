(* SBC7_12432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12432_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA1LD_0RE0LB_1RA0RF_1LD0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_12432_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0RF_1RA0LB_0RE1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12432_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE0LB_1RB0LA_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1RE0RB_1LB0RA_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12432_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE0LB_1RB0LF_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1RE0RB_1LB0RF_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12432_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0LA_1RF0RA_1RC0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12432_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0RF_1RB0LB_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12432_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0RF_1RB0RA_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12432_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0RF_1RB1LB_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12432_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0LD_1LC1RB_0RF0RA_---1RA_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12432_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0LD_1LC1RD_0RF0RA_---1RA_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12432_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0RD_1RF0LC_1LF1LA_1RC1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12432_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0RD_1RF1LE_1LF1LA_1RC1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12432_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LF1LD_0LE---_1LC0LA_0RA0LF_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12432_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LF1LD_0LE---_1LC0RF_0RA0LF_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12432_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LF1LD_1RE0LB_1RA1RD_0RE0LF_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
