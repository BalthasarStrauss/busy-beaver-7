(* BEC7_1450.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1450) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1450_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LA1LD_1RG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RA1RD_1LG1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1450_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_1LA1LF_1RC1LE_1RC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1450_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_0LE1RG_0LA1LE_1RC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_0RE1LG_0RA1RE_1LC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1450_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LE_1LA0RG_0RB1RA_0LD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1450_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1LB1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1450_05 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RC_0LA1LD_1LG0LF_0RD0RB_0LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1450_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF1RF_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1450_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1450_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LG_1LF1LA_0RD0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1450_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_1RG0LE_1LA1LF_1LA0LD_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1450_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RD_0RG1LA_1LA0LA_0RF1RB_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1450_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE---_1LA0RG_0LA1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE---_1RA0LG_0RA1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1450_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC1LG_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1450_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LB0LD_1RE---_0LF0RB_1RG1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1450_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF1LD_0RB1LG_0RB1RA_1LA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1450_15 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1450_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RA_1RE1LD_0LA0RE_1LG1LE_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1450_17 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1450_18 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1450_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF1LD_1RE1LG_0RB1RA_1LA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1450_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1RA1LE_0RB0LC_1LA1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1450_21 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LF0LD_1LE0LB_1RD---_1RG1LF_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1450_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LB1LD_0RB0RD_0LG0LA_1LA---_1RD1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1450_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1450_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD---_0LE0LG_1LA1LF_1RD0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
