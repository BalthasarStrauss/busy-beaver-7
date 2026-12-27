(* BEC7_1893.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1893) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1893_00 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1RF_1LE1RD_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD1LF_1RE1LD_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1893_01 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RG_0LE0RE_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LG_0RE0LE_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1893_02 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RC_0LD0LE_1RA1RC_0RG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0LC_0RD0RE_1LA1LC_0LG---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1893_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0LF_0RB1LE_1LD0LE_0LG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0RF_0LB1RE_1RD0RE_0RG0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1893_04 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD0RG_1RE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD0LG_1LE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1893_05 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LC0LD_1RA1RE_1LC0RG_---1LE_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RC0RD_1LA1LE_1RC0LG_---1RE_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1893_06 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RE_1LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LE_1RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1893_07 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1893_08 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LE0RD_1RE0LB_1RF1LC_0LA0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1893_09 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RG_1LE0RC_1RA0LF_0LE1LD_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LG_1RE0LC_1LA0RF_0RE1RD_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1893_10 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LB_1RD0LE_1RF1LE_1LG0RF_0RA0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1893_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA1RF_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA1LF_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1893_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RA1RD_---0LE_0RC1LF_1RB0LF_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0LA1LD_---0RE_0LC1RF_1LB0RF_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1893_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RA0RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LA0LD_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1893_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_1RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1893_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0RA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA0LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1893_16 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE1RD_---0RC_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_0LE1LD_---0LC_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1893_17 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1LE1RE_1RD0LF_0RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD1LF_1RE1LE_1LD0RF_0LB0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1893_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_1LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
