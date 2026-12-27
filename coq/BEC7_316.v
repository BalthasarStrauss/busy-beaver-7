(* BEC7_316.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 316) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_316_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_316_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1RG---_0LG1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_316_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RF_1LA0LD_0RG0RF_1RC0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD1LF_1RA0RD_0LG0LF_1LC0LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_316_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RA_1LA0LE_1LG1LF_0RA---_0LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_316_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_1LA1RE_0LC---_0LA1LG_1RB0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_316_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0LF0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0RF0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_316_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_1LD0RG_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_316_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LA1LE_1LC1RG_---0RA_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_1RA1RE_1RC1LG_---0LA_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_316_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_0LA0LE_1LA0LE_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_0RA0RE_1RA0RE_1LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_316_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_1LD1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_316_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RC_0LE0RC_0LF1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_316_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA0RE_---1LB_1LB0LG_1LF0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_316_12 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LF1LE_0LB---_1LG0LA_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_316_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0RE1RD_1LF0RD_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0LE1LD_1RF0LD_0RF1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_316_14 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1RA0LE_0LG1LF_0LD1LF_0LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_316_15 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LG1RD_1LA1LD_0LD0LE_0RB0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_316_16 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1RC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1LC0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_316_17 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LG1LD_1RE---_1LA1RF_1RE0LF_0RA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_316_18 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1RA0RF_1LD1RE_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1LA0LF_1RD1LE_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_316_19 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LD_1RE1RF_0LB---_0LA0RG_1RG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_316_20 : ~halts (TM_from_str "1RB1LE_1RC---_0LC1LD_0LE1RD_0LA1LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_316_21 : ~halts (TM_from_str "1RB1LE_1RC0LC_0LB1RD_1LA1RD_1LB0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RC_0RB1LD_1RA1LD_1RB0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_316_22 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1RF_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_316_23 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RC_0LA1LD_1LF1LD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_316_24 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0RC_0LE0RD_1LF---_1RB0LA_0LF1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
