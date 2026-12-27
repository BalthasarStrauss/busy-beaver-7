(* BEC7_029.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 29) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_029_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1LB_1RF0LE_1LD---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_029_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LC1LD_1RA1LG_1LA1LE_0RB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_029_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0RG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1LE_1LF0LA_0LG---_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_03 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_0LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1LD_0LC0RE_1RD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_029_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1LD_1LE1LF_0LF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_029_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1LD_0LE1LB_0RC---_1LA0LE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_029_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_1LB0LD_1RA0RF_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE0RD_1RB0RD_1LA0LF_1LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RG_1LE0RD_0LE0LF_1LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD1LG_1RE0LD_0RE0RF_1RA0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_10 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RD1RD_0RE1RB_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0LD1LD_0LE1LB_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA1LF_1LE---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_029_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LB_1LE1LG_1RF0LE_0LG1RA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_029_13 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1LD_0LE1LB_1RF0LA_0LG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_029_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_1LB1LG_1RA1LC_0RE0LG_0LB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_029_15 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RE1LA_---0LE_1RF0LG_1RA1LF_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_029_16 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1RB_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_029_17 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1RC0LE_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_029_18 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_1RC0LD_1LF0LE_1RA1LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_029_19 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD1LE_1RE---_1LF0LC_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_029_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0RD_1LG0LE_1LF---_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_029_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LE1LE_0RB0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_029_22 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RG0LD_1RE---_1LF1RB_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_029_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_0LF---_1LB0LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_029_24 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB1RG_0LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
