(* BEC7_973.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 973) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_973_00 : ~halts (TM_from_str "1RB1LB_0RC1RD_1RD1RE_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LD_1LD1LE_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_973_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RD0LC_0RD1LA_0LF0RB_1LG---_0LF1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_973_02 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LE1LD_1LE0RG_0RA0LC_---1RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_0RE1RD_1RE0LG_0LA0RC_---1LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_973_03 : ~halts (TM_from_str "1RB1LB_1RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD0LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RE_1RF1RE_1RD---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LE_1LF1LE_1LD---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_05 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RB_---1LE_1LD1LA_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_973_06 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1RA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1LA_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_973_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB0RE_0RB0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_973_08 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1LF_1RE1RD_1LA---_1LB0RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1RF_1LE1LD_1RA---_1RB0LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_973_09 : ~halts (TM_from_str "1RB1LC_0LC0RE_1RA1LD_1LE0LA_1LF0RB_0LC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_10 : ~halts (TM_from_str "1RB1LC_0LC1LG_0LA0RD_1LE---_1RF0RE_0LF1LB_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_973_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LE0RF_---1LG_0LG1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_973_12 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RG_1LF1RB_1LC0LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_13 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0LF_1LE---_0RC1LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=10 *)
Lemma bec7_973_14 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LG0LD_1RE0LA_0RF1LC_1LB0RE_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D E F [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_973_15 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_973_16 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LD_1RE1LC_0LF0RE_1RA0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_973_17 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD---_1LB0RF_0LB1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD---_1RB0LF_0RB1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_973_18 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA0LB_1LA---_0LG0RF_1RE0RE_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_973_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_0LE1LD_0RC0LF_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_973_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_---0LE_1RF1LE_1RE0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_973_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RF_1LA1RE_1RB1LF_1LG0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_973_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0RF0LG_0LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LC0LE_1LB0LF_1LG1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_973_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_1RC1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
