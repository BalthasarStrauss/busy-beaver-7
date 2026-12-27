(* BEC7_951.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 951) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_951_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RA1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LA1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_951_01 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_0RE1LG_1RF1RD_1LB---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_0LE1RG_1LF1LD_1RB---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_951_02 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_0RE1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_951_03 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_---0LE_1LB1LF_0LB0LB_1LB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_951_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RB0LF_1RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LB0RF_1LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_951_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD1LC_1LE0RF_1RA0LC_0RA1RE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_951_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LE0LF_1LG0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_951_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE---_1LF1LG_1LA0LG_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_951_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LB_1LF0RF_0LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_951_09 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LA1LG_0RE1RD_1LF0RE_0LF0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RA1RG_0LE1LD_1RF0LE_0RF0RC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_951_10 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD0RF_1RA---_0RG1RF_0RC0LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1RD0LF_1LA---_0LG1LF_0LC0RG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_951_11 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RD0LB_1RE1RC_1RA0RG_1LB1LC_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_951_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LC_1RA1LC_1RF0RA_1LB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_951_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1RF_1LE1RB_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RD1LF_1RE1LB_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_951_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LG_0RF---_0RB1RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RG_0LF---_0LB1LA_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_951_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_0LA1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_0RA1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_951_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_0RF1RA_1RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_0LF1LA_1LG---_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_951_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_1RF0RG_1RA0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_1LF0LG_1LA0RA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_951_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1LF_1RD1RG_0RA1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1RF_1LD1LG_0LA1LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_951_19 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF0LD_0RE1LG_0LC0RA_1RE1LC_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_951_20 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1LC_1RE0LC_0LG0RF_1RA1RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1RC_1LE0RC_0RG0LF_1LA1LD_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_951_21 : ~halts (TM_from_str "1RB0RE_1RC0RE_0LC0RD_1LA1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0RC0LD_1RA1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_951_22 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LB---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RB---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_951_23 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LC_1RA1LD_0RF1RE_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RD0RC_1LA1RD_0LF1LE_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_951_24 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LG_0RE0RF_1LC1RD_1RE0RA_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RG_0LE0LF_1RC1LD_1LE0LA_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.
