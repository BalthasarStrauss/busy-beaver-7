(* BEC7_782.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 782) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_782_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1RA---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_1LE0RD_0LE0LA_1RA1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_1RE0LD_0RE0RA_1LA1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_782_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_782_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_782_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD---_1RE0RC_1RF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD---_1LE0LC_1LF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_782_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_782_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_0LE1LG_1LB---_0RB0RD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_782_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_782_08 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0RE0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_09 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA0LD_1RB1LF_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_782_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RF_1RE1RG_1LC---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LF_1LE1LG_1RC---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_782_11 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD0RF_1LE---_1LA0LF_0RC1LE_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_782_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC0LA_0RF---_1RA0RC_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC0RA_0LF---_1LA0LC_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_782_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_1RE0LC_0RB1RD_1LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_782_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_0LE0RF_0RA1LB_0LE1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_0RE0LF_0LA1RB_0RE1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_782_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA0RD_1RC0LE_0RF---_1RD1RA_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA0LD_1LC0RE_0LF---_1LD1LA_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_16 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RC_0RF1LE_0LA0LB_1RC1LF_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF0LB_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LC1LA_0LA---_0LF1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_19 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RE_1LE0LG_1LF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_782_20 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LD1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_782_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LB_1RF0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_782_22 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LG_1RA1LE_0LD0RE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_782_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0LE---_1RE1LF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_782_24 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RE---_1RB1LF_1RA1LF_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.
