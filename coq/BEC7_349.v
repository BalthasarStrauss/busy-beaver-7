(* BEC7_349.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 349) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_349_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LC1LD_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RC1RD_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_349_01 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LC_0RD1RE_1LA1LG_1RE---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_349_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LC0LD_1RE1LD_1LF0RF_---1RG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_0RC0RD_1LE1RD_1RF0LF_---1LG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_03 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0RG_1LA1RD_1LF1RE_1LB0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LE_0LD0LG_1RA1LD_1RF1LE_1RB0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_349_04 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RA1LD_1LE0LA_1RF---_0LC1LF_1LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_05 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LB---_1RF1LE_0RG0RF_0LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_349_06 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1RE0RE_0RF1RE_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1LE0LE_0LF1LE_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_349_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE0RE_---0LA_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G E [0;1] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_349_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_1RG0RE_0LA1RF_1RE1RD_1RB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [1;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_349_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LC_0RD1RA_1RG0RF_0RE---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RC_0LD1LA_1LG0LF_0LE---_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_349_10 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RG1LD_1LE0LD_0RF0LB_---0RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RF_1LG1RD_1RE0RD_0LF0RB_---0LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_349_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RE_0LA1LE_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_349_12 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_349_13 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RF0RA_1LE1RG_0LB---_1RA0RF_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_0LF0LA_1RE1LG_0RB---_1LA0LF_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_349_14 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LG1RA_1LA0LD_1RF0RE_0LG1RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_349_15 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RA_1LE0RF_0LA0LE_0RG1LF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LA_1RE0LF_0RA0RE_0LG1RF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_349_16 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_1LB1LE_1LA---_1LB0LB_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RC_0LA1LE_0LG1LF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_349_18 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1LA0LC_1RF0RB_1RB1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_349_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LC0LE_1LF0LG_0RF1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_349_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_349_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LC0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
