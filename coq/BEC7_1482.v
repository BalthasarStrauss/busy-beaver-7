(* BEC7_1482.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1482) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1482_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE---_1LF0LG_1RA1LG_0LE0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0RE_---0RF_1LG0LG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_1LG0RF_0RC1LF_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF0RB_0RC0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1482_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1LB_0RC1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1482_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_1RG0RB_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1482_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RA_0LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1482_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LF0RD_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG1RC_1LF0LA_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF1LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1482_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LG1LE_0LF1RC_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1482_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RE1LD_1LA1LF_---0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_12 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0RE0RG_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LC_0LE0LG_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0LD1RE_0RF1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0RD1LE_0LF1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_0LC---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_0RC---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE0RD_0LE0LA_0RG1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LC_1RE0LD_0RE0RA_0LG1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=10 *)
Lemma bec7_1482_16 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LE_0LC1LC_1RF1RA_---1RE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD1RE_0RC1RC_1LF1LA_---1LE_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C D [0] [0] [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_17 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0RE1RD_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0LE1LD_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_19 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_0RE0RF_0RF---_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_0LE0LF_0LF---_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1482_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LC1RD_0LD0LA_---0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RC1LD_0RD0RA_---0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1482_22 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_1LE0RG_0LE1LA_1RB1RD_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD---_1RE0LG_0RE1RA_1LB1LD_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1482_23 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LG_1LA1LF_0LD---_1LD1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1482_24 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RE0LD_0LC---_1LB1RF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
