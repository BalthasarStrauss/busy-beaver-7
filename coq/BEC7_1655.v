(* BEC7_1655.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1655) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1655_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0RA_1RD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1655_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_0RG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_03 : ~halts (TM_from_str "1RB1LA_1RC1RC_0LD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0RD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_04 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_1RE---_1LF1RE_1LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LG_1LE---_1RF1LE_1RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_05 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1655_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_0RE1RD_1LF1RG_0LA0LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD---_0LE1LD_1RF1LG_0RA0RF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1655_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_---1LD_1LA0LG_0RE0RF_1RB1RC_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1655_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RC_0LE0LD_1RF0RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LC_0RE0RD_1LF0LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1655_09 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_0RA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1655_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE0RG_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE0LG_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1655_11 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1RG1RC_1LC---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1LG1LC_1RC---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1655_12 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RF_1LB0RC_0LB1LD_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD1LF_1RB0LC_0RB1RD_1LD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_13 : ~halts (TM_from_str "1RB1LB_1RC1LB_0RD0RE_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0LD0LE_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1655_14 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RC_0LD1LE_0LF1LA_0LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1655_15 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD---_1LE0LD_1LA0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1655_16 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0LG_1LE0LF_1RF1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_17 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1RE0RG_0RF---_1LC0RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1LE0LG_0LF---_1RC0LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1655_18 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_1LB---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1655_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RB_1LG0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1655_20 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1655_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_1LE---_1RF1LE_1RB0RF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1655_22 : ~halts (TM_from_str "1RB1LC_1LC0LG_0LD1LB_1RE0LD_0RE0RF_0LA1RE_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1655_23 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LF_0LA1LE_0LG1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1655_24 : ~halts (TM_from_str "1RB1LC_1RC1LA_1LD0RG_---1RE_1RC0LF_1LE1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G B [1] [1] [0;1] [0;1] 5000%N. Qed.
