(* BEC7_875.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 875) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_875_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LB_0LE1RC_1LF1LG_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF1LD_0LE---_1RF1LE_1LE1RG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_875_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD1LA_0LG1RE_1LF0LC_---1LE_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_875_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE0LD_0LC---_0RE0RF_1LG1LD_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_04 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0LG_0RE0RB_1RE0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_875_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RA_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_875_07 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD---_1RE1RD_1LF0RB_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD---_1LE1LD_1RF0LB_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_0LF---_1RG1LE_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1RF0LG_0LA1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RA0LG_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0RE1LA_0LF1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_1LD0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_875_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RG_1LA1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LA1LE_0LF1RB_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LA1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_1RC1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_875_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RB1LE_0LF1LA_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_875_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1LA1LG_1RE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_875_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RD0LG_0LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_875_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1RA1LG_1RF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0LE_1LE0RF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0RE_---0RF_1LG0LF_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_875_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0RF_1LF0LG_1RA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_875_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_0LG1LF_1RC0RG_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
