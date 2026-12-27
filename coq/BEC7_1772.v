(* BEC7_1772.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1772) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_00 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LC_1RE1RA_0RF---_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RC_1LE1LA_0LF---_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1772_01 : ~halts (TM_from_str "1RB1RG_0LC---_0RG0LD_1LE1RC_1LF1RE_0RD0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LG0RD_1RE1LC_1RF1LE_0LD0RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1772_02 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LE1LD_1RC1LB_1RF1LE_0RA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_03 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LE1LD_0LC---_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1772_04 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RB_1LE---_0RF0LE_0LD1RA_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LB_1RE---_0LF0RE_0RD1LA_0LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1772_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE0LC_0LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE0RC_0RF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1772_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE0RG_0LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE0LG_0RF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_07 : ~halts (TM_from_str "1RB1RG_1LB1RC_0RE0RD_0LC---_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1LC_0LE0LD_0RC---_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1772_08 : ~halts (TM_from_str "1RB1RG_1LC---_0LC1LD_1RD1RE_0RA0RF_1LC0RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RC1RD_1LD1LE_0LA0LF_1RC0LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD0LC_0RE1RA_1RE0RF_1LB1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1LD0RC_0LE1LA_1LE0LF_1RB1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1772_10 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LC1RD_1LA1RE_1RF---_0RD0LA_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RC1LD_1RA1LE_1LF---_0LD0RA_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1772_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LC_1LD1RF_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RC_1RD1LF_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1772_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0LE0LD_1RF1LD_0RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0RE0RD_1LF1RD_0LA1RC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1772_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1772_14 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE1RD_0RC0LE_0LD0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE1LD_0LC0RE_0RD0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_15 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_16 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1772_17 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_0RF0LE_0LD1LC_1LC1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_0LF0RE_0RD1RC_1RC1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1772_18 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1LA1LE_1RC0LE_1RA1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1RA1RE_1LC0RE_1LA1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1772_19 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD---_1LA1RD_1LF0RE_0LF0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_0LD---_1RA1LD_1RF0LE_0RF0RA_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1772_20 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1LA0LE_0LD1LC_1RC1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1RA0RE_0RD1RC_1LC1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1772_21 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_0LA1LC_1RC1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_0RA1RC_1LC1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
