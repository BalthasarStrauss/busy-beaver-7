(* BEC7_971.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 971) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_971_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE0LC_0LF1RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RB_0LF1LA_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_971_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE0LG_1LF1LC_1LA0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_971_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RB_1RE1LE_0LF1LA_1LD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RE_0RE1LE_0LF1RC_0LA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_0LG1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_971_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF0RC_1RB0LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RF_1LE0LG_0LA0LD_1RC1RD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RC_1LE1RD_1LF0LE_1RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LC_1RE1LD_1RF0RE_1LA1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_09 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD---_0LE0LD_1RA0RF_1LD1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD---_0RE0RD_1LA0LF_1RD1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_971_10 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1RB_1RE1LD_0RB0RE_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=111 *)
Lemma bec7_971_11 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RE0LD_0LB1LD_1RA1RF_1RG---_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1RA---_1RF1LE_0RB0RF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_13 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1RA---_1RF1LE_0RB0RF_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_971_14 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LD_1LE1RB_1LF0LG_1LA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_15 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1RC_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LD1LC_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_971_16 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RE1RD_0LA1RC_0RF---_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LE1LD_0RA1LC_0LF---_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_17 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_0RE0LE_0RE0RB_1RE0LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_971_18 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_1RE1LE_---0RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_1LE1RE_---0LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0011 *)
Lemma bec7_971_19 : ~halts (TM_from_str "1RB1LA_1RC0LB_0RD1RG_1LE0RF_1LB1RF_---0RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RB_0LD1LG_1RE0LF_1RB1LF_---0LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_971_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LF0LG_0RA1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_971_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RE_0LG1LF_---1RA_1RB1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_971_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_---1LE_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_971_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1RA1LE_0LF1RB_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_971_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RA_1LA0LE_1LG1LF_0LG---_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B C [1;0] [1;0] [1] [1] 5000%N. Qed.
