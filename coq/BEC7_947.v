(* BEC7_947.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 947) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=10 *)
Lemma bec7_947_00 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0LC_1LE1LC_0RF0LF_0LA1RG_1RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_947_01 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0LF_0RE0LD_1LC1RE_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0RF_0LE0RD_1RC1LE_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_947_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_947_03 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LG_1RE1LD_1RF0RE_0LF1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_947_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_0LB0LD_0RG1RF_0RD---_1RE0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E D [1;0] [0;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_05 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1RE_1RE---_1LF0RG_0LF1LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1LE_1LE---_1RF0LG_0RF1RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_947_06 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RC_0LE1LD_0LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_947_08 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1RF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_947_09 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LD0LC_1RA1RE_0RF0LB_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RD0RC_1LA1LE_0LF0RB_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_947_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LG0LE_1LF---_1LB1RF_0RC1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB0RF_0LE0LF_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB0RF_0LE0LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_947_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LE1LC_1LB0RF_---0LD_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_947_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA---_1RG0RE_1LF1RE_1LD0LF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA---_1LG0LE_1RF1LE_1RD0RF_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_947_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_1RG1RC_1RC1RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_1LG1LC_1LC1LB_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG1RF_0LD---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG1LF_0RD---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_947_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LG_0LA1LC_1RF0RF_1LA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RG_0RA1RC_1LF0LF_1RA0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_947_18 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_0LA1LD_1LA0RF_1RE1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_0RA1RD_1RA0LF_1LE1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_947_19 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0LD_0RB0LG_0LF1LE_1RA1LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_947_20 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_1LG---_1RC0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_947_21 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD1RC_1LA0RG_0LB1LF_1LB---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_0LD1LC_1RA0LG_0RB1RF_1RB---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_947_22 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD1RA_1LE1RG_1LB0LE_1LE1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD1LA_1RE1LG_1RB0RE_1RE1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_947_23 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1LB_1RF0LE_1LD---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_947_24 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC0LA_0RF1RG_1RA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC0RA_0LF1LG_1LA0LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
