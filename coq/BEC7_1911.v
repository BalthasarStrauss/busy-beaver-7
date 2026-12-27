(* BEC7_1911.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1911) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1911_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1RC1LE_1LG0LF_1RA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1911_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE---_0LC1RA_1RD1LA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1911_02 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE0LF_1RA0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE0RF_1LA0LC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1911_03 : ~halts (TM_from_str "1RB1LG_1LB1LC_0LD1RF_1LE0LA_1LF---_1RC0RF_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1911_04 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD1LC_1RE0RD_1LF1LC_0LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1911_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1911_06 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA0RB_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1911_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1RD_0LG1RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1LD_0RG1LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1911_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LF1RD_1RE1LD_0RB0RE_0LG0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1911_09 : ~halts (TM_from_str "1RB1LG_1LC0RG_0LC0LD_1RE1RB_1RF---_0LA1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_0RC0RD_1LE1LB_1LF---_0RA1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1911_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA1RD_1LE0RD_0RF---_1RC1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RA1LD_1RE0LD_0LF---_1LC1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1911_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_0LE1LC_1RF0RA_1RA0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_0RE1RC_1LF0LA_1LA0LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1911_12 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0LB_1RE1LD_0RF0RE_1LF0LG_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1911_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_1LE0RC_1LF1LB_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1911_14 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0LA_0LE1LD_1RA0LD_1RB0RB_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1911_15 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1RF1LE_1LA0LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1911_16 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_1RE0LG_0LF---_1RA1LA_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1911_17 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB1RD_1LF1RC_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1911_18 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD---_1LE0RA_1LF1RE_0LG0LF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD---_1RE0LA_1RF1LE_0RG0RF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1911_19 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1LF1RF_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1RF1LF_0LA0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1911_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0RE_1RA0LG_1RC1RF_---1RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD0LE_1LA0RG_1LC1LF_---1LC_0RD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1911_21 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA1LD_1LC0LD_0RG1RF_0RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA1RD_1RC0RD_0LG1LF_0LG---_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1911_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_0LA1RF_1RG0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_0RA1LF_1LG0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1911_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0RG---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_0LG---_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1911_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1RB0LD_0LC1RF_1LA0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG1RD_1LB0RD_0RC1LF_1RA0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
