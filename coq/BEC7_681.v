(* BEC7_681.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 681) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_0LA1LC_1RC1RA_0LG1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RF_0RA1RC_1LC1LA_0RG1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1LE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1RE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF0LF_---0RD_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF0RF_---0LD_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_681_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RF_1RE1LA_1LF1RE_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0LD0LF_1LE1RA_1RF1LE_0RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_681_04 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RC1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_681_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_1LG---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_681_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_0RE0RB_1LF1RG_1LA0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_0LE0LB_1RF1LG_1RA0RA_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat D A (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_681_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RC_0LB0RC_1LG0LF_1LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1LC_0LA0RG_1RF---_1LB0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_681_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF1LD_1RB0LG_0RB1LD_0LA---_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_681_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RE_1LA1RC_0RB0LF_1RD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LE_1RA1LC_0LB0RF_1LD0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_681_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_1LF0LG_0RE0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_681_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_0RE0LC_0LF0LG_1LA---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LB1LD_1RD0RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RB1RD_1LD0LE_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE1RG_1LA0RD_0LA1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE1LG_1RA0LD_0RA1RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_681_15 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LA_1LD1RE_---0LA_1LA1LF_0RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0111 *)
Lemma bec7_681_16 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LE1LD_0LB0RG_0LF0LB_1RG---_0RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0RB1LB_0RC1RA_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_18 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1RE---_1RA1LA_1LA1LE_0RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_681_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_1LE1LB_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_681_20 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE---_1LF0LF_1LA0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE---_1RF0RF_1RA0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_681_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0RD_1LA1LD_1LA0RE_0LG1LC_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_681_22 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_681_23 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_0RE1RC_1LF1RD_0LA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_0LE1LC_1RF1LD_0RA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_681_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RE1LE_1LD0LA_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
