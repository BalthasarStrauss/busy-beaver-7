(* BEC7_1990.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1990) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LE_1LD1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RE_1RD1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1990_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE1RF_0LD1RE_0LA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE1LF_0RD1LE_0RA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1990_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0LF0LE_---0LD_1LA1LC_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LB_0RF0RE_---0RD_1RA1RC_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1990_03 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA1RE_1LF0RE_0LF0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LC_1LA1LE_1RF0LE_0RF0RD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1990_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD0LF_1LE1RA_0LF0LB_1RD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD0RF_1RE1LA_0RF0RB_1LD0RF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B F (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=10 d1=10 *)
Lemma bec7_1990_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RD_0RA1LE_1RF0LE_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LD_0LA1RE_1LF0RE_0RG---_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1990_06 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1RG_1LE1RD_1LA0LE_0RA---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD1LG_1RE1LD_1RA0RE_0LA---_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1990_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_1LE1RD_---0RF_1LG1RF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_1RE1LD_---0LF_1RG1LF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1990_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_0RE1RD_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_0LE1LD_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LG_1LD0LE_0RF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA0RG_0RD0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1990_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1RA0LF_1LE1LG_1RG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1990_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RC0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1990_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1LG_0LD0LA_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LG0RD_0LE0RF_1RF1LD_1LA---_0RD0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LG0LF_---1LE_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF0LG_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1RF---_1LD1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1RA0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0RB1RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LD1LE_0LC0LF_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1990_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LG0LF_1LD1LD_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE1RA_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1990_23 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1RE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1LE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1990_24 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD---_1LB0RA_0RF0RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD---_1RB0LA_0LF0LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
