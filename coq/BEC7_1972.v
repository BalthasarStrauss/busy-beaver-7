(* BEC7_1972.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1972) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1972_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE1LE_1RA0LF_0LE---_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1972_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LB1RE_1LF1LG_---0LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1972_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF1LG_1LC1LG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LB0RD_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RA1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RF0LG_0RF1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_0LF0LG_1RC---_0RE1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_0RE---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RB1LA_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1RB0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1LG0LF_1LB1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1972_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_0LG0LF_1LG1LD_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1972_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1RA0LF_1LG1LD_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1RE0LF_1LC0LG_1LD1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1972_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RB0RD_1RE---_1LF0LG_1LA1LG_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_16 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1RE0RG_0RF1RG_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1LE0LG_0LF1LG_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE---_0LF1RA_0LG1RD_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1972_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE---_0LF1RA_0LG1RD_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LE---_0LF0LB_1RA0LG_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1RC1LE_0LF1LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1972_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE1LA_0LA0LF_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1972_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC0LD_1LE1LF_0RA1LD_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC1LD_1RE0LF_1LA1RD_1LA1LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1972_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1RE_1RC1LF_1LG1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
