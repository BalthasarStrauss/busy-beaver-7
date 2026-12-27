(* BEC7_1553.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1553) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1553_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE0LD_1LG1LF_1RG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RD1LE_1RF0LF_---1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1RF0RB_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LF0RB_1RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LG1LF_0LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_0LA0LD_0RF1RE_1LD1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_0RA0RD_0LF1LE_1RD1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1553_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RG1RD_1LE0RF_0LE1LA_0RD1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_0LG1LD_1RE0LF_0RE1RA_0LD1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1553_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0RD_1RF1RE_1RC1LG_1LE0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0LD_1LF1LE_1LC1RG_1RE0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD1LD_0LE1RF_1RA0LG_0LC0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1553_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD1LD_1LE0LF_1RA0LC_0LG---_0RE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LD1RC_1RA0RE_1LF1RE_1LG0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1RD1LC_1LA0LE_1RF1LE_1RG0RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1553_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1LG_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_12 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LE0RD_0RD0RB_1LF0LA_0RA---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF1RD_1LE1RD_0LF0LE_1RF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0RF1LD_1RE1LD_0RF0RE_1LF0LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1553_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE1LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1553_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_---1LE_0LG1LF_0RD1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1553_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LE_0LG0LF_0RA---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1553_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1LA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1553_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_0LA1RF_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1553_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1RA1LE_0LF1RB_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1553_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LG_1LA1LD_---1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1553_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF0RD_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_1RF1RC_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG0LA_1LF0LA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1553_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0LA1LF_0RD---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
