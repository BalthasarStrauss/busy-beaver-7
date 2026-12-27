(* BEC7_1160.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1160) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1160_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LC_1LF0LE_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1160_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RG_1LC0LE_0LF---_1RG1LD_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1160_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA1LE_0LC0RF_0RG1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1160_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC1LF_0RB---_0LE1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1160_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF1LE_0LC1LE_1LA---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1160_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA0LE_0RB1LF_0LG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1160_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC1LF_0LA---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF1LE_0RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE1LE_0LG0LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1160_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_0LE1RE_1RB1LC_0LG1RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1160_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LG0LF_0RE---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_---0LE_0RF1LE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LA0LD_0RF1RE_1LD1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RA0RD_0LF1LE_1RD1LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE0RD_0LE0LA_1RG1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LC_1RE0LD_0RE0RA_1LG1LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1160_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RD_1RE1RD_0RF---_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0LD_1LE1LD_0LF---_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_15 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD---_0RG0LA_1RF0LE_0RF0RG_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_16 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LD1LE_0LA0LF_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_17 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RG_1LE0RD_0LE0LA_---0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LG_1RE0LD_0RE0RA_---0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_18 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RE_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LE_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1160_19 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LF1LD_1LE---_0RE0RA_0LG0RA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1160_20 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RE0RD_---1RC_1LF1RE_0RG0LF_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA0LC_1LE0LD_---1LC_1RF1LE_0LG0RF_1RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1160_21 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LE1LA_---0RB_1RF0LC_1RA0RG_0RF1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1160_22 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0RC_0LE1LG_0LA1LE_1LA0LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1160_23 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LF_1RE0RD_1RA1RG_1LA0LB_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1160_24 : ~halts (TM_from_str "1RB1LC_0LB1LA_0RD1RG_1RF1RE_---0RC_1LB0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_0LD1LG_1LF1LE_---0LC_1RB0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
