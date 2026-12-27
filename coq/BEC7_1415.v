(* BEC7_1415.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1415) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LG_0RG0LF_1RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RE_0LE0LF_0RC1LD_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1415_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LC1LD_0LA1LE_1RF0LG_0RF0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RD1RC_1LE1RD_0LA0LE_1RG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0LD1LC_1RE1LD_0RA0RE_1LG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_04 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG1LD_1LE1RB_0RB0RE_1RE1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_05 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LE1LD_1LC1RF_1RD0LG_---0RD_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1415_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RG_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1RG_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0RE1LE_0LF1LC_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1LE0RC_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_---1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1415_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1415_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1LG1RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1415_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LC1RD_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RF1LB_---0LF_1RA0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1415_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LA1LE_0LF1RC_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1LA1LG_0LC0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1415_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LG1LE_0LC0RF_1RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA0LE_1LC0RA_0LE0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC0LF_0RB---_0LC1RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0RE1LF_0LC---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA0LE_0RE1LF_1LG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LG1LF_0LC---_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1415_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1RF_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1415_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF1LG_1LF0LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
