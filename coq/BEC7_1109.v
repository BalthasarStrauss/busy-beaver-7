(* BEC7_1109.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1109) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1109_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LE_1LF1LD_0LG1LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1109_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LE_1LF1RB_0LG1LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1109_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RF_1LE0RD_0LE0LA_1RG---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1LD0LF_1RE0LD_0RE0RA_1LG---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1109_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RC_0LE1LB_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1109_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_0RB1LB_1RA0RB_1LA0RG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1109_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0LB_1LA1LG_0RB0RE_0LC0LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1109_06 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0RB_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1109_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RG1RD_---0LE_1LB1LF_1LA0LD_1RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1109_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LA0LG_0RE0RA_0LC1RB_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1109_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LA0LG_0RE0RA_0LC1RB_1RF0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1109_10 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE1RD_1RC0RC_0LA0LE_0RB1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_1RE1LD_1LC0LC_0RA0RE_0LB1LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1109_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1LC_0LB0RD_1LF---_0LA0LG_0RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1109_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_0RA1LE_1RA1LE_---1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1109_13 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RC_0LE1LG_---1LA_0LA1LF_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1109_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LC_1RE0RD_1LA0LC_0LG1LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1109_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RA_1LE0RD_0LE0LA_0RE1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LA_1RE0LD_0RE0RA_0LE1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1109_16 : ~halts (TM_from_str "1RB1LG_0LC0LD_1LE1LA_---1LC_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1109_17 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD1LB_1LE0LC_1LA0LC_0RA0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1109_18 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1109_19 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LC_1LA0LE_1RF1LE_1RD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1109_20 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD---_0LE0LD_1RA0RF_1LD1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD---_0RE0RD_1LA0LF_1RD1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1109_21 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD0LC_1RE1LC_1RF0RE_0LA0LB_1LB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1109_22 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_0RE0LG_0LC0RE_1RE1LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1109_23 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1109_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RG0LD_1LE---_0LF1LE_1RA1LA_1LE0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.
