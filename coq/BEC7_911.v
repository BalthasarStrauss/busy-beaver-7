(* BEC7_911.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 911) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_911_00 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RD_0RE---_0RF1RE_1LG0LA_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD1LD_0LE---_0LF1LE_1RG0RA_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_911_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_0RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_0LG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_911_02 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1LC_0LE0RD_1RC1LA_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_911_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RB_0RE0LC_1LA1RG_1LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LB_0LE0RC_1RA1LG_1RA0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_911_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF1LD_1RE1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_911_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0RB1LG_1LB1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_911_06 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RB_0RD1LE_0LA0LB_1LG1RF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_911_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LG_1LB0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_911_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1RD1LE_1RG0LA_0LB1RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_911_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RC_1LE0RE_---0LA_1LA1LF_0RB1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_911_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_0LG1RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_911_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_911_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LD0LA_0LG1LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_911_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LB0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_911_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RC_1RF0LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_911_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0RE1RE_---1LA_0LA1LC_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0LE1LE_---1RA_0RA1RC_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_911_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0RF---_0RB1RA_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_911_17 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_911_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC0RG_0RB1RF_1LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC0LG_0LB1LF_1RA0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_911_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1RA1LF_0RB0LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_911_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE1RD_1RC0RD_---1RF_0RC1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE1LD_1LC0LD_---1LF_0LC1RA_1RF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_911_21 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD1LB_1RE1LC_0RF1RE_0LA0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_911_22 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LA0LB_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_911_23 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LB_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_911_24 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0LC_0RD1RE_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
