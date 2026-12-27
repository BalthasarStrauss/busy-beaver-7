(* BEC7_085.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 85) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_085_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_1RE0RF_1LA0RA_0RE0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LG_1LE0LF_1RA0LA_0LE0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_01 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LF1LD_0LE0RD_1RF1LG_1RD1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_085_02 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1LE_0LB0LG_1RF1LE_0RC0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_085_03 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RB_0LA0RE_1LF1RE_0RG0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA1LB_0RA0LE_1RF1LE_0LG0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_04 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LG_1LE1LG_1RF1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_085_05 : ~halts (TM_from_str "1RB1LC_0LB1LC_1LA1LD_1RE---_0RG0RF_1RD1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RC_1RA1RD_1LE---_0LG0LF_1LD1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_06 : ~halts (TM_from_str "1RB1LC_0LC1LB_0LA1RD_1LE---_1RF1LE_1RG0RF_0LB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LF_1RE0LD_0RE1RF_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_085_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RE_0LD1RB_0RF1RC_0RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0LE_0RD1LB_0LF1LC_0LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_085_09 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LA1LD_1LA1RF_1LB1LE_---0RG_0RF1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_085_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_085_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_0LA0LE_0LD0RA_0RC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_0RA0RE_0RD0LA_0LC1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_085_12 : ~halts (TM_from_str "1RB1LD_0LC0RA_0LF1LD_0LE---_1LB1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_085_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_1LB0RG_0LF0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LE_0LG1LF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_085_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RC_0LD1LE_1RF0LD_1RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LC_0RD1RE_1LF0RD_1LG0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_085_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_1LA1LF_0LD---_0LB1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_085_17 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LB1LA_0RF0LC_0LA1RG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1RG_1LA0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_085_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0RE_0LF1LE_1LG0LD_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF1RD_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_1RC1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_085_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1RB0LF_0LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_085_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0LF0LG_0RB1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_085_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA---_1RG1RE_1LF0RE_0LF0LD_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA---_1LG1LE_1RF0LE_0RF0RD_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
