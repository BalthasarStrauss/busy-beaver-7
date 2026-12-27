(* BEC7_334.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 334) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_334_00 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_1RB---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_1LB---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_334_01 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_334_02 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_0LB1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_334_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_0LB1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_334_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LC0LD_1RE1LD_1RF0RE_1LB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_334_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_334_06 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD---_0RE0RD_1LA1RF_1RD0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD---_0LE0LD_1RA1LF_1LD0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_334_07 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_334_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_334_09 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD1LA_1RE1LD_0RF0RE_0LB1RD_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_334_10 : ~halts (TM_from_str "1RB1LG_1LC---_1LE1LD_0RD0LB_1RF1LC_1RG0RG_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_334_11 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD0RC_0LE0LG_1RF1LE_0RB0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_334_12 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LF0RD_0LB0RE_0RD1RF_1RD0LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_334_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RC_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LC_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_334_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RD1LC_1LA0RD_0LE1LF_---0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_334_15 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RE_0RF1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0LE_0LF1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_334_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_334_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_1LA1LE_1LF1LB_---0LG_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_334_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_0LD1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_334_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_1RE1RD_0RG1RF_0LB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_334_20 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1LE0LA_0RG1LF_0LF0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD0LB_1RE0RA_0LG1RF_0RF0RD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_334_21 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_334_22 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RC_1LE0LA_0LF0LE_1LA1LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_334_23 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RD1LC_0RE0RD_0LF1RA_1LG0RA_1LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_334_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_0LE1LG_0RB1RE_0RD0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_0RE1RG_0LB1LE_0LD0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.
