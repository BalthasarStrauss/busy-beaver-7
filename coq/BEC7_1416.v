(* BEC7_1416.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1416) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1416_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1LA0LE_1LC0LF_0LG0RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1416_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_1RD0LF_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1416_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0LC1RD_1RA1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1416_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1LG1RE_---0LC_0LD1LA_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1416_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1LG1LE_0LD1RC_---0LA_1RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RC_1RE1LD_0LF0LA_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1416_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RC_1LD0LE_1LF1LA_1RC1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RE_1RE1RD_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LE_1LE1LD_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1416_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0RE1RF_1LF0RD_0LF1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_0LE1LF_1RF0LD_0RF1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1416_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_0RE---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1416_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF1LG_0RE---_1LD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD---_1LE0RD_1RF1RA_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD---_1RE0LD_1LF1LA_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_1416_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LE0LD_1RC---_0LG1LF_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE0RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE0LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1416_15 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LB1RE_1LF0LG_1RC1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1416_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB1LF_---1RB_1RG0RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LE_0RB1RF_---1LB_1LG0LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_17 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RC_0LD0LE_1RF1RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LC_0RD0RE_1LF1LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1416_18 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_1RE1RG_0RF0RE_1LF0LC_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1416_19 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0RE_0LE---_1RA1LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1416_20 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LA0LD_1RE0LC_0LF0RG_---0RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RA0RD_1LE0RC_0RF0LG_---0LD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1416_21 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE0RF_1LC1RD_1RE1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE0LF_1RC1LD_1LE1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1416_22 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LD0LD_1LA0LG_1LB1RF_1RE0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_23 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LC1RD_1LA0RE_0RG1RF_---1LC_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_0RC1LD_1RA0LE_0LG1LF_---1RC_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1416_24 : ~halts (TM_from_str "1RB1LD_1LC---_1LA0LD_1LE1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
