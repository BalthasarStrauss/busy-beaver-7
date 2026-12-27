(* BEC7_1837.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1837) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1837_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE0LD_1LG0LF_1RC---_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE1LF_0LA1LE_0LG0LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LG0LF_0RD0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG0LA_0LA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0LG1LF_0LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LG_0LF1LE_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1RE0LE_0LF1LE_1LA---_1LD1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1837_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0RA_1LE1RD_0RC0LE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0LA_1RE1LD_0LC0RE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_08 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_1RA0LA_1RF0LE_0RF0RG_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD---_1RE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RD---_1LE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1LE1RD_1RD1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_1RE1LD_1LD1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_11 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1LA---_1RF1LE_0RB0RF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1LA---_1RF1LE_0RB0RF_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_0LE1LG_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD1RC_0RB0LE_---1LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_15 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LE0RD_0RB0RD_1RA0LG_1RD1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_16 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LE0RD_0RB0RD_0LF0LA_1LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_17 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LE0RD_0RB0RD_1LF0LA_1RB---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1837_18 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LD_1RE1RB_0RF---_1LA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_19 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RE0LD_1RD0LA_1LF1RC_1LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1837_20 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RE1LD_1RA0LC_1LG0RF_0LE1RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1837_21 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1LE---_1LF0LG_1RA0LD_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_22 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1RC_1LE1RD_0LA0LE_---1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1LC_1RE1LD_0RA0RE_---1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_23 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LA_1RE0LD_0RE0RB_1LG0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1837_24 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA0LD_1LE0RD_0RB---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
