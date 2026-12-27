(* BEC7_1324.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1324) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0LB_0LE1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LF1LE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1324_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0RG_1LA0LG_0LG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_1LA1LG_0RD0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1324_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0RE_0LF1LE_1LG0LD_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1324_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LD0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1LF0LG_1LB0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1324_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1RC1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1324_10 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---1LE_1RD0LF_1LG0LB_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1324_11 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LF0LD_1RE0RA_1LA0LE_1RD1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1324_12 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1RA0LF_1LA0LE_1LG1RE_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1324_13 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RF0RD_0LE0LG_1LA0LD_1RA---_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_14 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RE_1LB1RD_0RG0RF_1RC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1LE_1RB1LD_0LG0LF_1LC0LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1324_15 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RC_1LA---_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1LC_1RA---_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1324_16 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0LF_0LA0RD_1LC0LG_1RA1LE_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1324_17 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RE_1RF0LE_0RF0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1324_18 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LB_0RE0RD_1LF1LC_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1324_19 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_1LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1324_20 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0LE1LG_1LA0RC_1RA0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1324_21 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LD0LC_1RD1RE_1LA1LF_1RB1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0RD0RC_1LD1LE_1RA1RF_1LB1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1324_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD---_0LA1LG_0LD0LF_0LE1RC_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1324_23 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG1LB_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1324_24 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0RG_0LF1RB_1LD0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
