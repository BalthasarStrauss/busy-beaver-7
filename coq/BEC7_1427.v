(* BEC7_1427.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1427) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1427_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA0LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1427_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RC_0LA1LD_1LG0LF_1RB0RB_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1427_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RA1RD_1LD1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1427_03 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RD1LB_0RD1RA_0LA1LG_1RD0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1427_04 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE1LD_1LB---_1RF1LE_0RA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1427_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0LE1LB_0LF---_1LA0LF_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1427_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_0LC---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1427_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RD1LC_1RE0RD_1LA0LG_1LE---_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA1LC_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1427_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1LE1LB_1RC0LA_0LA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LE_1RE1RB_1LC0RA_0RA1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1LE1RD_0LA0LE_1RA0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1RE1LD_0RA0RE_1LA0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RG_1LE1RD_1LF0LE_0RA1LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1LG_1RE1LD_1RF0RE_0LA1RE_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_12 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD0RC_1RE1LA_1RC1LE_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1427_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LC_0RD1RE_1LA0LG_1LE---_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0LF_1RE1LD_1LA0RE_0LG1LC_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1427_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD---_1LA1RE_1LF1LE_1LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_1LG1LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RD0LA_0LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1427_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RB1LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1427_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1LB0LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1427_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE0RG_1RE0LA_1RG1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1427_21 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1427_22 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_1LE1LB_0LB---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1427_23 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LA0LB_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1427_24 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LC1LA_1RF0LB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.
