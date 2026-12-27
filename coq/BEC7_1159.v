(* BEC7_1159.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1159) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1159_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RE1LD_0LE0LD_1LF0RG_1LA---_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1159_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_1LG0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD1LA_1LF1RE_1LF0LA_---1LG_0RD0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1159_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1RC_1LE1RD_0LA0LE_1RG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1LC_1RE1LD_0RA0RE_1LG0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1159_04 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF0RB_1RE0LD_0RE0RB_0LG0LA_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1159_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0RD0RB_1LA0LG_1RD0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_1LF---_1RD0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_1RG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_1RG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1159_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RB1RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1159_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_1RA1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG1RE_1LG0LF_---0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RA0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1159_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RG_1RA1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0RA1LE_0LF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1159_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LE1RE_1LF0LC_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LG1LE_0LG0LF_1RE---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LA1LE_0LF0RE_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1159_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RG---_0LG1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG0RE_0LF---_1LC1LD_1RB1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1159_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LA1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LE_0LD1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1159_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_1LF1LA_1RA---_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1159_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LF_1RA1LE_0LF1RC_0LC1RG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1159_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF1RA_0LG---_1RB0RC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
