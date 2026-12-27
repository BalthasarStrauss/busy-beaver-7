(* BEC7_443.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 443) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_443_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD---_0RE1LD_1LA0LF_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_443_01 : ~halts (TM_from_str "1RB1LC_1LC---_1LF0RD_0RC1RE_1RC0LG_1RE1LA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_443_02 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_0RF0RE_1RC0RD_1LG---_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_443_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_1RF1RB_---1LG_1RC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_443_04 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB0RG_0RC1RB_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_443_05 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0010 *)
Lemma bec7_443_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_---1LE_1LF0LE_1RG0LA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LE_---1RE_1RF0RE_1LG0RA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_443_07 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_0RB0LF_1RD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_443_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE1RD_1RC0LD_0LA1LB_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE1LD_1LC0RD_0RA1RB_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_443_09 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD---_1LE0LC_1RF0RF_0LG0RE_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_443_10 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_443_11 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0LD_1LE0LA_1RF1LC_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_443_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_0LF1RC_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_443_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1LB1RF_0RG---_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1RB1LF_0LG---_1RF1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_443_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RG_1LA0LE_1LD1LF_1LB---_0RD0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_443_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA0RE_1LG0LF_1LE1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_443_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_1LF0LE_1LA0LD_1RC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_1RF0RE_1RA0RD_1LC0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_443_17 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD0LF_1LB0RE_0RD1RC_1LC1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_443_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_443_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_443_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_443_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_1RE1RB_1LA0LG_1LE0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_443_22 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LB0RC_1LA1RG_1RA0RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_443_23 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RC_0RA0LD_1LF---_1LB1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LC_0LA0RD_1RF---_1RB1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_443_24 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_0LC1RF_1RC0LA_0LG1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
