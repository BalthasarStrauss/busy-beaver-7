(* BEC7_712.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 712) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_712_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA---_1RE1RD_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA---_1LE1LD_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_712_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RC_---1LE_0LF1LG_1LB0LE_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_712_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_0LE0LD_1RE0RB_1RG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_0RE0RD_1LE0LB_1LG1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_712_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0RF0LG_0LG0RF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_712_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1RB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_712_05 : ~halts (TM_from_str "1RB1LE_0LC0LC_1RA0LD_1LC0LA_1LB1RF_1RC0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_712_06 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE0LF_1LA0LG_0RD1RE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_712_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RF_0LE1LA_1RA0LD_0RC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LF_0RE1RA_1LA0RD_0LC0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_712_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_0LA1LB_1LF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_712_09 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD1LC_0RD1RE_1LF1LG_---1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_712_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LC_0RD1RE_1LF1LC_---1LA_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_712_11 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RF1LD_1RA0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_712_12 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LE_1LD1LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_712_13 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LC1LD_0RA0RF_1RD---_0LE0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RC1RD_0LA0LF_1LD---_0RE0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=010 *)
Lemma bec7_712_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RA_1LE0LD_0LF0RG_1RG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LA_1RE0RD_0RF0LG_1LG---_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_712_15 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RD_0LF1LF_0LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_712_16 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_712_17 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB1RF_1LA0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_712_18 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RG0RD_1RE---_0LA0RE_0LB1LC_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_712_19 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_1LG---_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_712_20 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0RB0LE_1LC0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_712_21 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE0LD_0LB1LE_1RA0LF_1LA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_712_22 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1LC_0LE0RD_1RC1LB_1LG0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_712_23 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1LD1RC_0LF1LF_1LA0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_712_24 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LF_1LD1LE_1LB1LG_1LA0RC_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
