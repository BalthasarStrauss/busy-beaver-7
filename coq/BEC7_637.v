(* BEC7_637.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 637) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_637_00 : ~halts (TM_from_str "1RB0RG_1LB1RC_0RA1LD_1LE1RD_1LF0LE_0RB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1LC_0LA1RD_1RE1LD_1RF0RE_0LB0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF0LC_0RA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF0RC_0LA1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_637_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE1LD_1LF0RF_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE1RD_1RF0LF_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LD_1RA1RF_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RD_1LA1LF_0LA0RB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_0RD1LE_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_0LD1RE_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_637_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_0RD1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_0LD1RE_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0LE_1LD0RF_1RF0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0RE_1RD0LF_1LF0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_0LF0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_0RF0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1RD_0RA1LE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE1LD_0LA1RE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_637_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_637_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF0LG_1LA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RD0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_637_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1RD_1LE0LG_1RA1LF_1RD---_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_637_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LC1LF_0RA1RF_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_0RF0LG_0LC1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_637_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_637_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF0LG_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1RB0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LE_1LF0LG_1RA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LG_1RF1LG_---0RA_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_637_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF0LD_1LE1LG_1RA0LF_0RE1LD_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_637_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1RD_0RE1RA_1RF---_0LF1LC_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LB_1LG1LD_0LE1LA_1LF---_0RF1RC_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1RB_0LF1LA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1RB_0LF1RA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_637_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LF_0LF1RA_0LG---_1RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
