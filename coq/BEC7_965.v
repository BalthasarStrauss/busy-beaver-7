(* BEC7_965.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 965) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_965_00 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1RC_0RB0LD_1LF1RF_1LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1LC_0LB0RD_1RF1LF_1RC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_965_01 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LF_1LA1LD_1LA0RE_1RD1LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_965_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1LA1LF_1LD1RA_0LG---_0RE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_03 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LC_1LE0LF_1LA1RC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_965_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_965_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_1LB0LE_1LD0LD_0RC0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_965_06 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1LD_1RE0LC_1RF1LE_0LG0RF_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_965_07 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_---1LE_1LF0LE_1LG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_965_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_965_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RG_1LE0RA_1LA0LE_1RD1RA_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_965_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA1RG_1LC---_1LG1RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA1LG_1RC---_1RG1LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_11 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LA1RC_1LE1LD_0LF---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_965_12 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LD0RG_1LB1LE_1LB1LF_0LA---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_965_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0LF1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0RF1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_---0RE_1LC1RE_0RE0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_---0LE_1RC1LE_0LE0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_15 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1LA1RE_1RC1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_965_16 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1RE---_1LF1RE_1LB0LF_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1LE---_1RF1LE_1RB0RF_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_965_17 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1RA_1LE---_1LA1LG_0RB0LD_0LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_965_18 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RC0RE_0LA1LC_1RC1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LC0LE_0RA1RC_1LC1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_965_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RE1RG_0LA1LE_1RC1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LE1LG_0RA1RE_1LC1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_20 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_21 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD0LB_1RA1LD_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_965_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RG---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LG---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_965_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LG_1LA0LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_965_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF1LG_1LD1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
