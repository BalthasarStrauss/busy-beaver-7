(* BEC7_1347.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1347) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1347_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1347_01 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB1LG_0RC1RB_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_02 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE1LG_1LF---_0RF1RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RE_1LA0RF_---1RC_0RG1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LE_1RA0LF_---1LC_0LG1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1347_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LC0LA_1LE1RD_1LB0RF_1RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RC0RA_1RE1LD_1RB0LF_1LE0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_0RF1RD_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_0LF1LD_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1347_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RG_0LA1LE_0LD1LF_1RB1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1347_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0RG---_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0LG---_0LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1347_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RB_1LA0LE_0LF0LB_1RD1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_1347_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RF_0LG0LE_1LA0LE_1RB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LF_0RG0RE_1RA0RE_1LB0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1347_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB1LF_0LC0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1347_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1RC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1347_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RF0LG_1RG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1347_13 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RC0LE_0LF1RG_1RD---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1347_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LB_1LB1LA_1RF0LD_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1347_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LC---_1LA1LB_0RG0RB_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1347_16 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_1LE0RD_0LA1RF_0LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1347_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_1LE0RD_0LA1RF_0LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC0LF_1RD1LE_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_19 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1LD_1LC0LB_1RF0LE_0RF0RG_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1347_20 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_21 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LC1LD_1RE1RB_---1RF_0RG1LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RC1RD_1LE1LB_---1LF_0LG1RD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1347_22 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RB_---1RF_0LD1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LB_---1LF_0RD1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1347_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RG_1RD1RF_---0RE_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LG_1LD1LF_---0LE_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1347_24 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RE1LD_1LA0LF_1LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
