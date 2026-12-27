(* BEC7_1408.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1408) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1408_00 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD0RC_1RE1LB_1RC1LE_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1408_01 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0RE_0RE---_0RF0RC_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0LE_0LE---_0LF0LC_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1408_02 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LC_1LE1LF_1LA1LC_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1408_03 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1408_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RE_0LA1LC_1RC1RF_1RC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LE_0RA1RC_1LC1LF_1LC0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1408_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RF0RD_0LE1LD_1LB1RC_0RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LF0LD_0RE1RD_1RB1LC_0LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1408_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LE1LD_1LA1LF_0RB1RA_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1408_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_1LA1LF_0RB1RA_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1408_08 : ~halts (TM_from_str "1RB0LD_1LC1LD_---1LA_1LB1LE_1RF0LG_0RF0RD_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1408_09 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LA_1RF---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1408_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1408_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_1LA0LE_0RC0LD_0RB1RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B F [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1408_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA---_1RB1LE_1LF1RE_1LD0LA_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1408_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RC_1LE1RA_1LF0RD_1RC0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LC_1RE1LA_1RF0LD_1LC0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1408_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RD_1LF1LB_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1408_15 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA---_1RE1LD_1LC1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1408_16 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD---_1LE0RD_0LF1LE_1RC1LB_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1408_17 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_---1LE_1LF0LE_1RG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=3 qL=- d1=111 *)
Lemma bec7_1408_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RE_1LE1LF_1LA1LD_1RG0RA_---1RB") c0.
Proof. solve_becpos7_vm 1000%N 3%nat E F (@nil Sym) (@nil Sym) [1;1;0] [1;1;1] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1408_19 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_1LA1LE_1RC0LG_1RB1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1408_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC0LA_0RF1RG_1RA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC0RA_0LF1LG_1LA0LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1408_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_0LE0LG_1LA1LE_0RB1RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1408_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LD0LC_1RE1RB_0RF1RE_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0RD0RC_1LE1LB_0LF1LE_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1408_23 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_1RA1LD_1RB0LD_1RE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_1LA1RD_1LB0RD_1LE0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1408_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_1LG1RA_1LA1LE_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1] [1] [0;1] [0;1] 5000%N. Qed.
