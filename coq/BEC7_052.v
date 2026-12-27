(* BEC7_052.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 52) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_00 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LA0LD_0RE0RD_1RF1LA_1RG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_0RA0RD_0LE0LD_1LF1RA_1LG1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_052_01 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF---_1LA1RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF---_1RA1LG_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_052_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1LF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1RF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_052_03 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD0RB_0LB1RC_1LF---_1LG0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD0LB_0RB1LC_1RF---_1RG0RF_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_052_04 : ~halts (TM_from_str "1RB0LC_0RC1LA_0RD---_1LE1RF_0LB0LE_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_0LD---_1RE1LF_0RB0RE_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_052_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD---_1LA1RG_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RD0LA_1RE0RF_1RB1RC_0LG1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0LD0RA_1LE0LF_1LB1LC_0RG1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_052_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_0RE1RA_1LC0RD_1LA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1RE0RF_1RB1RC_1LE1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1LE0LF_1LB1LC_1RE1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0RD_1LB1RE_1RF1RG_0RB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0LD_1RB1LE_1LF1LG_0LB0RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_10 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_1RE0RG_1LB0RD_0LB1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_1LE0LG_1RB0LD_0RB1RE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_052_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RF_1LA1LD_0LA0RE_0LB1RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RE_0LA1LC_1RC1RF_1RC0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LE_0RA1RC_1LC1LF_1LC0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_052_13 : ~halts (TM_from_str "1RB0LD_1LC---_1LA1RC_0LE1LD_1RF0LE_0RF0RG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_052_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_0RA0LE_1LF---_1LB1RF_0RC1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_15 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LB1LE_1LA---_1LB0LD_0RC1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_052_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG1RF_0RB---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG1LF_0LB---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_052_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1RB_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_052_18 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_052_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RE1LA_1RC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_052_20 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_0LE1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD---_0RE1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_052_21 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LD1LD_1LE---_1RF1LC_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_052_22 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1RE1RD_1LF0RE_0RA1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1LE1LD_1RF0LE_0LA1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_052_23 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_0RG1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_0LG1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_052_24 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD1LC_1RE0RD_0LB0RE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
