(* BEC7_1651.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1651) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1651_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1LD_1RF0RB_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1RD_1LF0LB_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1651_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD1RF_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1LF_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC1LC_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC1RC_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LD1RC_0RE0LD_1LC1RF_1LB0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RD1LC_0LE0RD_1RC1LF_1RB0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_1LA1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_1RA1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1651_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1RC_1LE0RE_1LF0LG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD1LC_1RE0LE_1RF0RG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1651_06 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LB_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1651_07 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RE_1RA0LE_1RA0LF_1LE0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LE_1LA0RE_1LA0RF_1RE0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1651_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD1LE_1LB0LA_1LA0LE_1RA---_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD1RE_1RB0RA_1RA0RE_1LA---_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_09 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RA1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LA1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1651_10 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0RA_1LE1RA_0LB0LF_1LB0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD0LA_1RE1LA_0RB0RF_1RB0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1651_11 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1RC_1LE0RC_0LE0LF_1RA1RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0LD1LC_1RE0LC_0RE0RF_1LA1LD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1651_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF---_1RA0LG_1LF0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1651_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LF_1LD1LA_1LD1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1RA0LG_0RG1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1651_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LE_1LG1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LG_1RA1RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1651_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LF_1LD1RE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LB1RE_1LF1LG_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1651_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0RE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1651_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1651_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1651_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
