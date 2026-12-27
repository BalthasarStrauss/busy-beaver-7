(* BEC7_1303.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1303) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LE0LA_1RC1LF_1LE1RD_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_1RE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD---_1LE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_0LA0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_0RA0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_03 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF0LD_1RE1LD_0RB0RE_0LG0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1303_04 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF0RA_1RE1LD_0RB0RE_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE1RB_1LA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF1LD_0LE0LG_1LA---_1LC1RF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LD0LB_1RE0LE_---1RF_0LA0RG_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1303_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RC0LD_1LE0RA_1LF0LG_1LA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_09 : ~halts (TM_from_str "1RB1LA_1LC1LE_---1LD_1LA0LA_1RF0LE_0RF1RG_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1303_10 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE0LG_1RF0LE_0RF0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1303_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RE1LG_0RE0RB_1RE0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1LD_1LE0LA_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_13 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA1RB_---1LE_1LF0LD_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1303_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF1LE_1RB1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RA1RE_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_1LF1LA_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1303_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_1RA1LF_1LG0LE_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1303_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_1LD1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1303_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LE_0LF0RA_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LC1LE_0LF0RE_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF1RB_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LE1LE_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1303_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE0LA_1LF1LG_0RA0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1303_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RF1LE_0LF0RD_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
