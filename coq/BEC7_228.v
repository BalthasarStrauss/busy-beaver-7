(* BEC7_228.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 228) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_228_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LG_1RA1LD_---1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_228_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_0LF0LF_0RC1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_228_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC0LF_0LB---_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC0LF_0RG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_228_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF0LE_1LC1LC_1LA---_0LC0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_228_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LG0LF_1LD---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_228_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_1RD0LF_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF1LF_0LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1RD1LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_228_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LC_0LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LG0LE_0RC0LF_1LA1RD_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_228_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1RA1LE_0LG0LC_---0RB_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RF_1LD0LE_1LA1LD_1RC0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_228_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_0RE1RD_1LF1RE_0LA0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0LG_0LE1LD_1RF1LE_0RA0RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LC1RD_0LA---_0LA1RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RC1LD_0RA---_0RA1LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0RF1RE_0RC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0LF1LE_0LC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LD0LA_1RF1RE_1LD0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LG_0RD0RA_1LF1LE_1RD0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_228_17 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0LA_1RE---_0LA0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0RA_1LE---_0RA0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_228_18 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RC_1RE1RG_0LB---_1LB0LB_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_1RF0RE_0LD1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_1LF0LE_0RD1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_228_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RC_1RE0RC_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LC_1LE0LC_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_228_21 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_0LF0LG_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_228_22 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA1RG_1RE0RD_0LF0LG_---1LG_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_228_23 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LB0LG_1RE1LD_0RF0RE_1RB1RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_228_24 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1LF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1RF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
