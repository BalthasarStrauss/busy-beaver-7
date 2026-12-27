(* BEC7_2059.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2059) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2059_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LG_1RG---_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2059_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2059_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RD0LE_1RB1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2059_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LA1LD_1RD1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RA1RD_1LD1LA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2059_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE0LG_1LA0RD_0LA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE0RG_1RA0LD_0RA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2059_05 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RD1LB_0RD1RA_0LA1LG_1RD0LF_---0LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_2059_06 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LA1RD_1RE0LB_0RC0RE_1LD1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RA1LD_1LE0RB_0LC0LE_1RD1RG_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2059_07 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RF1LD_0RE1LA_---1LB_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2059_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD---_1LE0RC_0LE0LF_1RF0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD---_1RE0LC_0RE0RF_1LF0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2059_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1LG_0RB1RA_0RB1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1RG_0LB1LA_0LB1LC_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2059_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1LA0RD_0LD0RD_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2059_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1LE0LA_1LF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_2059_12 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LB_1LD1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [0;1] [0;0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2059_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1LE0RD_0LE0LF_1RA1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LG_1RE0LD_0RE0RF_1LA1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2059_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RC_1LE0RE_---0LA_1LA1LF_0RB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2059_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1LF1RE_1LA0LE_0RG1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2059_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2059_17 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RC_0LA0RE_1RD1LE_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2059_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LC1RD_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RC1LD_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2059_19 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2059_20 : ~halts (TM_from_str "1RB0LG_0LC0LA_0LD1LC_1RE0LC_1RF0RF_1RB0RE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_2059_21 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LA1LF_0RB0RC_1LB---_1LA0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2059_22 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1LD_1LE0LD_1RB1LG_0RF0RE_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2059_23 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=001 *)
Lemma bec7_2059_24 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LD_1LE0LA_1RF1LC_1RA0RF_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.
