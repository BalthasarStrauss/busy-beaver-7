(* BEC7_1013.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1013) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1013_00 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1LB_1RC---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1013_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE---_1LG1RF_1LA0LF_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0RF1LC_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1013_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE1LD_1LC0LD_---0RA_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE1RD_1RC0RD_---0LA_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1013_04 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RD0RC_0LE1RC_1LA1LE_0LG0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1013_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LD0RC_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RD0LC_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_06 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1013_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RE_1LB0LB_1RA0LF_1LG0RC_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1013_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0RF1RE_1RB1LE_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_---1LE_0LG1RF_1LA0LB_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE0LF_---0LF_1LA1LD_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE0LF_---0LF_1LA1LD_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1013_12 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD1RG_1LE0RD_0LE0LF_0RC1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD1LG_1RE0LD_0RE0RF_0LC1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1013_13 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_0RE0LB_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_0LE0RB_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1013_14 : ~halts (TM_from_str "1RB1LG_0LC---_1RE0LD_0LC1LD_0RF1RA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE0RD_0RC1RD_0LF1LA_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_15 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_0RG0LC_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1013_16 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_1RE0LC_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1013_17 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RA1LD_1LE0LA_1LF0RB_0LC1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1013_18 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LC1LD_1RE0LD_0RE1RF_1LB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1013_19 : ~halts (TM_from_str "1RB1LG_0LC1RE_---0LD_1LA1LD_0RF0RE_1RB1RG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1LE---_0RC1LC_1RA0LG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1013_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RE_1RC1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1013_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_1LE---_0RE1LF_0LA0LD_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RF0RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1013_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RF1LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
