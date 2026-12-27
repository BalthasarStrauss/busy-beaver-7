(* BEC7_755.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 755) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_755_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0LD_1LB1LG_0LA1LF_1RB0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_755_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1LF0LE_1LB1RF_1LG0LF_1RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_755_02 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LG_1LE0RF_1RC1LA_0RD1RC_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_755_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LA1LC_0RC0RD_1LB1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_755_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_0LE1LD_1RB0LF_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_755_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LF1RE_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_755_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_755_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG0RF_1RG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG0LF_1LG---_1LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_755_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RC_0LE1LD_1RB0LF_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_755_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RC_1LF1LE_0LF---_1RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_755_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_755_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1LG---_1LA1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_755_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1RC1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_755_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LB0LF_0RB0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_755_14 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1RF0LE_1LB0LB_1RG1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_755_15 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RF0LE_1RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LF0RE_1LG---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_755_16 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0RC_0RE0LA_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0LC_0LE0RA_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_755_17 : ~halts (TM_from_str "1RB1LE_0LC1LB_1RE0LD_1LA1LA_1RF0LG_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_755_18 : ~halts (TM_from_str "1RB1LE_0LC1LD_1LD1LB_0LE---_1RF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_755_19 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RB_0LD1RE_1LF1LB_0LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LB_0RD1LE_1RF1RB_0RE1RG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_755_20 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA1LF_1RD0LE_1RC1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA1RF_1LD0RE_1LC1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_755_21 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_0RD0RB_0LF1LE_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_755_22 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0RC_1LA0LE_0LD0RG_1RC1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_755_23 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RC_1LA0LB_1RC0LE_1RG0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LC_1RA0RB_1LC0RE_1LG0LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_755_24 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF0LG_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
