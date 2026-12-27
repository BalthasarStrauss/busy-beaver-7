(* BEC7_1172.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1172) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1172_00 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1LG_1LE0RD_0LB1LF_1LE1LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1172_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD1LF_0LB0RD_1LA0RF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1172_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RF_0LA0LE_0LG1LA_0RC0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LF_0RA0RE_0RG1RA_0LC0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1172_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LC0LD_1RA1LA_1RF---_0RG1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RC0RD_1LA1RA_1LF---_0LG1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1172_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_1RB0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_1LB0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1172_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1LE1RF_1RG1RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1RE1LF_1LG1LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1172_06 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1172_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_0LF1LF_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1172_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_0LF1RE_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1172_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1RE0LG_1LA1LE_0RB1RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1172_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1LD_1RA1LB_1LA1LE_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1172_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RG1LA_1LA0RD_1LF1LC_1RA---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1172_12 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_1LA1LC_1RF0RF_0LG0RE_0LA0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1172_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1172_14 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_0RE1RG_1LF0RE_0LF1LC_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_0LE1LG_1RF0LE_0RF1RC_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1172_15 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_1RB1LB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1172_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1RA1LD_0RC0LD_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1LA1RD_0LC0RD_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1172_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_0LG1RA_1LA1LE_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1172_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RE1LD_0LG0LF_1LA0LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1172_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LF1LD_1RD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RF1RD_1LD0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1172_20 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF0LD_1RE1LG_0RB1RA_1LA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1172_21 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LD1LD_1LE---_1LF1LC_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1172_22 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0RD_1LA1LD_1LA0RE_0LD1LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1172_23 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LE0LD_1LB0LG_1LA1LE_0RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1172_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RC_1LC0LE_---0LA_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
