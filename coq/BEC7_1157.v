(* BEC7_1157.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1157) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF1RD_0RA1LE_0RC0LE_1LE1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF1LD_0LA1RE_0LC0RE_1RE1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=0001 *)
Lemma bec7_1157_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_1LE1RA_1LC0LF_1LG0LF_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_1RE1LA_1RC0RF_1RG0RF_1LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1157_02 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD0RB_1RF0LE_0LD1RC_1RA---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD0LB_1LF0RE_0RD1LC_1LA---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1157_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD1LE_1LB0LC_1LF1RA_0LB---_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G B [0;0] [1;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1157_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE0LB_0RG1LF_1LE0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE0RB_0LG1RF_1RE0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1157_05 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RB_0RA0LE_0LD1LF_1LD---_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LB_0LA0RE_0RD1RF_1RD---_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1157_06 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA1LE_1RC0LE_0RD1RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA1RE_1LC0RE_0LD1LA_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1157_07 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RG_0RE---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LG_0LE---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LA_1LG0LF_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LE_1LF---_1LA1LG_0RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1157_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RF_1LF1LG_1RA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1157_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RD1LE_1RF0LG_0LF1RA_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1157_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1157_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_0LE1LF_1RA0LG_1RE0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1157_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_0LF0RD_1LA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1157_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LF_1LD1RA_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_0LE0LF_1RA1LF_1LG0LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_0LE0LF_1LC0LF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0LE0LG_1LF1LG_0RD---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1157_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE---_1LF1LC_1LA0LE_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LC1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1157_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1RF0LG_1RG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RE1LB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_0RC1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1157_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
