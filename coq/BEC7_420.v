(* BEC7_420.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 420) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LF_0LA1LE_0LG0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_---1LF_0RC0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0LA1LE_0LG0LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_420_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1RE0LE_0LF1LE_1LA---_0LG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_1LF1LD_1LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_05 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0LA_1LC1LG_1RF0LE_0RF0RC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_420_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LD1RA_0RA0LE_1LF---_0LG1RC_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_1LE0RD_0LF1LB_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_420_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0LD_1LE1LG_0RE0LC_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0RD_0RD0RB_1RA0LG_1RD0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_420_10 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LD0LC_0RE0RG_0RF1RD_0LA0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_1RD0RC_0LE0LG_0LF1LD_0RA0LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1RC_1RE0RC_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0LD1LC_1LE0LC_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_12 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_1LE0RD_0LE0LF_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_1RE0LD_0RE0RF_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0LA0RD_---1LF_1LG0LE_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_0RE1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1LE1LA_0RE0LF_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1LE1RA_0RE0LF_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LE_0LF1RB_1LA0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0LB1LE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_420_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RF1LD_1LF1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_420_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1LE_0LD1LF_0LA---_0RF1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1LB0LF_0LG---_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RA1LE_0LF0RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_420_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RB1LE_0LF1RA_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_420_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1RA1LE_0LF1RA_0LC---_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
