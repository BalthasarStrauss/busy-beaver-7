(* BEC7_1624.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1624) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1624_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0LF_1RE0RC_1LA1RC_0LE---_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D E [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_0LA1LC_1RC1LC_1RF1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RF_0RA1RC_1LC1RC_1LF1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_1LE---_0LF1LA_1LG1LC_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1624_03 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RD1LB_0LA1RF_1LC0LG_0RF0RA_---0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1624_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RC_1RC1LD_0LF1LG_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1624_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LG_1LA1LE_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LC1LB_1LA0LE_0RB0RG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1624_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1RA1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1624_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1RD_1LA0RD_0LF1LG_1LA1LF_1LF0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LG_0RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RG_0LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1624_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_1RA1LB_0LE0LD_1RC---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LF_1LA1RB_0RE0RD_1LC---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1624_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RC_1LA0LF_1LD---_0LE1RB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1624_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1LE0LG_1LA1LE_0RB1RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1624_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0RD_1LE0LE_1LA0LD_0RB0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1624_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=0011 *)
Lemma bec7_1624_15 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RG_1LA0RF_0LA1RD_---0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LG_1RA0LF_0RA1LD_---0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G A E [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1624_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_1LE0RF_1LF0LE_0LB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LG_1RE0LF_1RF0RE_0RB0RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1624_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0RG_1RF1LA_1LF0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1624_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1LF_0LB1LA_0RE0RC_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1624_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RF_1LD0LF_0LG0RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_20 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD1RF_1LA0RC_0LA1LD_1RD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD1LF_1RA0LC_0RA1RD_1LD1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1LD_1RD1RC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RA1RD_1LD1LC_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1624_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0RC_0LA1LD_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0LC_0RA1RD_0LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1624_23 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_0LE1LD_0RB0LA_0LG---_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1624_24 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LB_1RE1RG_---1LF_1LC0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.
