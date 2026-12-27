(* BEC7_2086.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2086) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2086_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_2086_01 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD---_1LE0RA_0LF0LE_1RC0LG_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0LD---_1RE0LA_0RF0RE_1LC0RG_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2086_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA1LE_1RC0LE_0RD0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA1RE_1LC0RE_0LD0RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RC_0RE0LD_1LC1RF_0LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LC_0LE0RD_1RC1LF_0RD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2086_04 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE0RF_1LF1RE_1RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE0LF_1RF1LE_1LB0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2086_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RG_0RE1RD_1LF0RE_0LF0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LG_0LE1LD_1RF0LE_0RF0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF---_1LA0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2086_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LE_1RC1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LB_1LF0LG_1RA1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1LA1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_0LF0LG_1RC---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LC0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LE0LG_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RD0LF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1LF0LG_1LC0RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2086_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RF---_1LE0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2086_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LG_1LF1LG_1LB---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0LG1LF_1RA0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2086_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LG_1LC0LF_---1LE_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2086_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LA0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2086_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE0RE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2086_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LE_1LC1LA_1RA0LF_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2086_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LG_0LG0LF_1LE---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
