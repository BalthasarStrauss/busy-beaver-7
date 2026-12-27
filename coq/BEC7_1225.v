(* BEC7_1225.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1225) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1225_00 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RC1RD_1LF0RA_0LA1LG_0LF0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1225_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RG0RB_0LA0RD_0LF---_1LC0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1225_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0RF_1LA---_1LA0LE_1RG0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0LF_1RA---_1RA0RE_1LG0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1225_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1225_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LF_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1225_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1RC_0LG0RF_---0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1225_06 : ~halts (TM_from_str "1RB1LF_0LC---_0LD0RB_1RE1LC_1RF0RE_0LA1LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1225_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LG0RD_1RE0LB_0RF0RE_0LG1LD_0LA1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1225_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0RC_1LA1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1225_09 : ~halts (TM_from_str "1RB1LF_0LC1RD_---1LD_1LE1LG_1RA0LC_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1225_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1225_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1225_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_1LE0LD_1RF1LD_0LG0RF_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1225_13 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE1LD_0LB---_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1225_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1225_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1RG_0LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1225_16 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LG0LE_0LF0RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1225_17 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RG_1LD0LE_0LF1LA_1RG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1225_18 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LC1LB_0RD1RE_1RF0RG_1LA0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1225_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RC_1LE1RD_0LA0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LC_1RE1LD_0RA0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1225_20 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE1RD_0RB0RD_0LG1LF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1225_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1LE0RE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1225_22 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_1RE0RD_1RA1RF_0RD0LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1225_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1RD_0LG1RE_0RF0RE_1LA1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1LD_0RG1LE_0LF0LE_1RA1LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1225_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RB1LD_1LC1LE_0LF0RB_1LD0LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
