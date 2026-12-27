(* BEC7_1251.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1251) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1251_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_1LF---_1RA1LF_0RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1251_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LD_0LE1LB_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1251_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RE1LD_1LD0RF_---1LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1251_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_0LE1RF_1RA1LE_1LF0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1251_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG1LD_0RD1LE_1LF0LG_0LB---_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1251_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LB_1LC0LD_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1251_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1RC0LE_1LC0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1251_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB---_1RA1LE_1RF0LG_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1251_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_0LE0LG_1LC0LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1251_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_0LE0LD_0RF0RG_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_0RE0RD_0LF0LG_1LC---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1251_10 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LG_1LB---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1251_11 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LD_1RA0LE_0LB1LF_---0LG_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LD_1RD0RD_1LA0RE_0RB1RF_---0RG_1RD1RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1251_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LE_0LC1LG_1RA1LC_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1251_13 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD---_1RE1LD_0RF0LG_1LF0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1251_14 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_1RF0LE_0LG1LC_---1LG_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1251_15 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_0RA0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1251_16 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RF_---0LE_1LG0LF_1LG0LC_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=100 *)
Lemma bec7_1251_17 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD---_0LD1LE_1LF0LE_1RA1LG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD---_0RD1RE_1RF0RE_1LA1RG_0LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1251_18 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE0LD_1LB1LF_1RA---_1RE0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1251_19 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RC1LD_0LC1LE_0LG0LF_0LE0RB_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1251_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RA0LC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1251_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_0RE0LG_1LA---_1LC0RF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1251_22 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_1LE---_0RB1LB_1RB0RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_1RE---_0LB1RB_1LB0LG_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1251_23 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_---1RE_1RA0LF_0LE1LF_0RF1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1251_24 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
