(* BEC7_323.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 323) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_323_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD---_0RE1RA_1LF0RD_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_0LD---_0LE1LA_1RF0LD_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_323_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LC_1LE1LA_1RF1LG_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_323_02 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RC_0LE1LD_1RF0LE_0RF1RG_1LG1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_323_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LF1LE_0LB---_1LB1RE_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_323_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_323_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RG_1LA1LE_1LA1LC_0RB1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_323_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG1RF_1RB---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG1LF_1LB---_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_323_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RG1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LG1LE_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_323_08 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RA0RD_1RE---_1RF1RB_1LG1RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1LA0LD_1LE---_1LF1LB_1RG1LD_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_323_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LF1LD_1RE1LD_0RB0RE_0LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_323_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RB_1RE---_1LF1RE_1LG0LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LB_1LE---_1RF1LE_1RG0RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_323_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_0LD1RF_1LB0LC_1LB---_1LC1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_0RD1LF_1RB0RC_1RB---_1RC1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_323_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC1LF_0RG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_323_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RE1RG_0LA1LE_1RC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LE1LG_0RA1RE_1LC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_323_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1RA1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_323_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1LB0LG_1LA1LE_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_323_16 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1LF0LE_0LG0LD_1RC0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_323_17 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD---_1LE0RF_1RC1LA_0RG1RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD---_1RE0LF_1LC1RA_0LG1LG_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_323_18 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1LG_0LA0RD_1LF0RC_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_323_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE1LA_1LA1LF_1RF1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_323_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_323_21 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RC_1RB1LA_1LB1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_323_22 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RD1LC_0LE0RD_0RC1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_323_23 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RC0RD_1LB1RE_1RA1LE_1LA0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_323_24 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0LE0RD_1RB1LF_0LG0LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.
