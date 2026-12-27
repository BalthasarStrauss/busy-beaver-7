(* BEC7_1312.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1312) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1312_00 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LC_1LB0RE_0RF1LE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RC_1RB0LE_0LF1RE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1312_01 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1LF_1LE1LF_0LA0LB_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1312_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF0RB_0LD1RE_0RB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF0LB_0RD1LE_0LB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1312_03 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RA_1LF0RE_1RD1RE_1RC0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LA_1RF0LE_1LD1LE_1LC0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1312_04 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LC_1LE1LF_1LA1RC_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1312_05 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1312_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RF_1LA1LD_0LA0RE_0LB1RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1312_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LG1LD_1LA0RF_0RB1RA_0LA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1312_08 : ~halts (TM_from_str "1RB0LD_0LC1LA_1LA1LC_1RE0LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1312_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_1LA1LF_0RB1RA_0RC1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1312_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LE1LD_1LA1LF_0RB1RA_0RC0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1312_11 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_0LG1LE_---1RF_0RF1LA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1312_12 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RG0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_0RA1RD_1LG0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1312_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1LG1LE_1LB0LE_0RC1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1312_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LA0LD_1RF1RE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RA0RD_1LF1LE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1312_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RG_1LA0LE_0RC0LD_0RB1RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1312_16 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_1RF1LE_1LA0LC_0RG---_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1312_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_0LA1LE_1LA0RG_1LF1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA---_0RA1RE_1RA0LG_1RF1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1312_18 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_1LC0LF_1RA---_0LG1RD_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1312_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RG1RD_1LA1LG_1LA1LD_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_1312_20 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_0RE0RB_1LF0RG_1LA0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_0LE0LB_1RF0LG_1RA0RA_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat D A (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1312_21 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE0LG_1LB0RD_0LB1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE0RG_1RB0LD_0RB1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1312_22 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RD1RC_1LE1RA_1LF1LG_1RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0LD1LC_1RE1LA_1RF1RG_1LG0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1312_23 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RC0RD_1LB1RD_1LF1LE_0LG---_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1312_24 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_0RD1RE_0RF0LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_0LD1LE_0LF0RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
