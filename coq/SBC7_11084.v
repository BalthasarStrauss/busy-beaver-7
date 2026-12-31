(* SBC7_11084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11084_00 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1LC_0RE1RE_0RF0RD_0RB0LB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11084_01 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1LC_0RE1RE_0RF0RD_0RB0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11084_02 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1RD_1LE0RA_---1LF_0LB0RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD1LD_1RE0LA_---1RF_0RB0LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11084_03 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1RD_1LE0RA_---1LF_1LB0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD1LD_1RE0LA_---1RF_1RB0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_11084_04 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1RD_1LE0RA_---1LF_1RE0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD1LD_1RE0LA_---1RF_1LE0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11084_05 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RG1RD_1LE---_0LC0LF_0RB1LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_11084_06 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RF0LD_---1LE_0LC1LG_0RB0LA_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_11084_07 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RF0LD_---1LE_0LC1LG_0RB1RF_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11084_08 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11084_09 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11084_10 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11084_11 : ~halts (TM_from_str "1RB1RC_1LA1RB_0RE0RD_0LE---_0LF0RG_1RG1LE_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11084_12 : ~halts (TM_from_str "1RB1RC_1LA1RB_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11084_13 : ~halts (TM_from_str "1RB1RC_1LA1RB_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11084_14 : ~halts (TM_from_str "1RB1RC_1LA1RB_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
