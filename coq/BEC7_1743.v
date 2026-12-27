(* BEC7_1743.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1743) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_00 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RD1LD_1LE0LA_1RB---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_01 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1LB_1LE0LG_0RE0RB_1RE0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1743_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC0RD_1LE0LA_1LF1LG_---0LG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1743_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF0RG_1RD1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1743_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1LA1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1743_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LG1LE_0LG0LF_1LC---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1743_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RE1LC_0LF1LG_1RA0LE_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LC1RD_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1743_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LE0RC_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1743_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LF1LE_0LF0RA_1LA0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1743_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1RC1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1743_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LG_1LF0LD_1RA1LD_0RD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RF_0RE---_1LE0LA_0RG0RF_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1743_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RC_0RC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1743_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RE_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1743_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF1RE_0LC1LE_1RA---_0LC0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LG0LA_1LF0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG1RC_1LF0LA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_1LE1LF_0LA---_1LG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1743_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0RF1RD_1RA1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1743_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_1RD0LF_1LD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RG_0RE---_1LF0RE_0LF0LA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LG_0LE---_1RF0LE_0RF0RA_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1743_24 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB---_0LE0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RB---_0RE0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
