(* BEC7_900.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 900) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_900_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LE_0LA1LE_0LD0LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_900_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0RF1LC_1LB0LD_1LE---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_900_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1LF_0LA1RE_---0LC_0LD1RG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_900_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1LA0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_900_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RA0LE_1LF0LG_1RB0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_900_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0LF0LG_0RD1LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_900_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_900_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LF1LG_1LD1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_900_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_900_09 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RC0LE_1LD1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_900_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LG1RF_1RE0LB_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RG1LF_1LE0RB_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_900_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD0LC_1LA---_1LA0RF_0RG1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD0RC_1RA---_1RA0LF_0LG1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_900_12 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LC_0RD1RE_1LF1LC_---1LA_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_900_13 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LB_0RE0RD_1LF1LC_1RC---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_900_14 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0RC_1LA0LG_0LF---_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_900_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_900_16 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_0RE1RE_1LF0RD_0LG1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_0LE1LE_1RF0LD_0RG1RC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_900_17 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0RE0RE_1LG1RF_0LA1LF_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_900_18 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_1LA1LE_---1LD_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_900_19 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_1RF0LE_1LA0LD_0RB---_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_1LF0RE_1RA0RD_0LB---_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_900_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF0RA_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_900_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LG_1LA0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_900_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RB_0LD1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_900_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG0LF_1LB0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_900_24 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0LB0LF_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.
