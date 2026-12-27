(* BEC7_948.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 948) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_948_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_0LC1LB_1RA1RF_0RG0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_0RC1RB_1LA1LF_0LG0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_948_01 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LC_0RE1LB_---1RF_0RG1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RC_0LE1RB_---1LF_0LG1LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_948_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RE0LD_0LE0LG_0LF0RA_1RF0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LE0RD_0RE0RG_0RF0LA_1LF0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_948_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RF_1RD1RF_0RE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LF_1LD1LF_0LE0RG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_948_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1LF0LE_1LD0LD_1RC0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_948_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LE1RF_0LA1LA_1RD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RE1LF_0RA1RA_1LD0LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_948_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1RF1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_948_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_948_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RC_1RB1LA_1LB1RE_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0011 *)
Lemma bec7_948_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_0LE0RC_0LA1RF_1LA---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LG_0RE0LC_0RA1LF_1RA---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_948_10 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RC_1RF1LA_1LF1RG_1RC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_948_11 : ~halts (TM_from_str "1RB0LF_0LC---_0RC0RD_1LE1RD_1LF1LA_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_948_12 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LC_0LE0RD_1RC1LA_1LC0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_948_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1LD_1RD1LE_0LA1RF_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_948_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0LE0RD_0RB1LG_1RD1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_948_15 : ~halts (TM_from_str "1RB0LF_0RC1LE_0LD0LE_1LC---_1RA0LB_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_948_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE0RG_1RC1RE_0LA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE0LG_1LC1LE_0RA1RC_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_948_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LA_1RE1LD_0LC0RE_1RD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_948_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1LA1LB_0RB1RA_1LA1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_948_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LC0LD_1RE0RE_1LA1LE_1LD---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RC0RD_1LE0LE_1RA1RE_1RD---_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_948_20 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LC0LD_1RE1LD_0RE0RB_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_948_21 : ~halts (TM_from_str "1RB0LG_0LC0LA_0LD1LC_1RE0LC_1RF0RF_1RB0RE_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_948_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB---_0LA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_948_23 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_948_24 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_1LE1LB_1RF---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
