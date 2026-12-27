(* BEC7_1344.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1344) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RF_1LE---_1LC1RF_1RG1RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LE1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1RC1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1RC1LF_0RF1LE_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1RC1LF_1RC1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_0RE0LF_1RC1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1344_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LG1RF_1RA0LE_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1344_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1LA_1LG1LF_0LD---_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LB1LE_1LF0LG_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1344_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LG---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LA0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LA1LF_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1LF0RB_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LE_---0LF_1RF1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0LA1LE_1LE0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1344_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD---_0LE0LG_0LF1LD_1RB0LG_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LG_0LF0LD_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_17 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1RE0RF_0LF---_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1LE0LF_0RF---_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_18 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1RE0RG_0RF0LB_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1LE0LG_0LF0RB_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1344_19 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD---_0LD1LA_1RA1LF_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD---_0RD1RA_1LA1RF_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1344_20 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD---_0RE1RD_1LF0RD_0LF1LA_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LG_0RD---_0LE1LD_1RF0LD_0RF1RA_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_21 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1LA_1RE1LD_0RB0RE_0LG0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1344_22 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD1RA_1LF1RE_1LF0LA_---1LG_0RD0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1344_23 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RC1LB_---0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LC1RB_---0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1344_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LC1LD_1LE1LG_1RA1RE_0RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RC1RD_1RE1RG_1LA1LE_0LB1LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
