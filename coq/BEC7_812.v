(* BEC7_812.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 812) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_00 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_01 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE1RC_0LF0RE_0LG1LE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1LE_0RB1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE1RG_1RF1LE_1LA1LG_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_812_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_0RF1LC_1RD0LC_1RA0RG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_0LF1RC_1LD0RC_1LA0LG_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_812_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RD_1LA1LE_1RF0RE_0RG1RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LD_1RA1RE_1LF0LE_0LG1LE_0RD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_06 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD1LF_1RE---_1LA1RE_1LG1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LA_0LD1RF_1LE---_1RA1LE_1RG1LD_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_812_07 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RB_0LE---_0RF1LA_1RG1LC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LB_0RE---_0LF1RA_1LG1RC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_812_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA0RE_1LA0LF_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA0LE_1RA0RF_1LG0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_812_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RC_1LA0RE_1LF---_1RB0RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LC_1RA0LE_1RF---_1LB0LG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_812_10 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RB1RF_0LC0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LB1LF_0RC0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_812_11 : ~halts (TM_from_str "1RB0LA_1LC---_0LG1LD_0RE0LG_1RF1RE_1LG0RC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RG1RD_0LE0RG_1LF1LE_1RG0LC_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_12 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE1LD_1RE0LC_1RG0RF_1LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE1RD_1LE0RC_1LG0LF_1RA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_812_13 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RG_1RF0RF_0LC0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LG_1LF0LF_0RC0LE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_812_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_0RF1RE_1RF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RF1RA_0LF1LE_1LF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_15 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0LD_0LC0RF_1RE1RB_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0RD_0RC0LF_1LE1LB_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_812_16 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_0LE0RF_1LA0RA_1LF0RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_0RE0LF_1RA0LA_1RF0LE_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_812_17 : ~halts (TM_from_str "1RB0LA_1RC1LD_0RD0RE_1LB0LD_1RF0RE_1RG---_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_812_18 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1RC_1LE1LA_1RF1LE_0RG0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_19 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0LD_0RF0RE_1RD---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0RD_0LF0LE_1LD---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_812_20 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0LC1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_21 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_1LA---_1RF0LE_0RF0RG_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_812_22 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_23 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD0RC_1RE0LA_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0LD0LC_1LE0RA_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_812_24 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0LG_1RE1LD_0LF0RE_1RG1LA_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
