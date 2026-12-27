(* BEC7_1374.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1374) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1374_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RD1LB_0LE0RD_1RA1LF_0LG0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1374_01 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LC1RA_0LA1LE_1LA0RF_1RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1RC1LA_0RA1RE_1RA0LF_1LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1374_02 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LG0LE_1LF1LD_0RE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1374_03 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_1LE1LG_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1374_04 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RA_1RE1RB_1LF1RE_0LG0LF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LA_1LE1LB_1RF1LE_0RG0RF_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1374_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RA_1LA1LE_1LA0LG_0RB1RA_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1374_06 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RA_---0LE_1LB1RF_1LG0RF_0RB1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1374_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RC1LA_1RE1LD_---1RF_1LD1LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1374_08 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD1LE_1LE0RD_0LF1LE_1RC1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1374_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RE1LD_1LC1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1374_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RD_1LF1LB_0LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1374_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_1RC1RA_1RC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_1LC1LA_1LC1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1374_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RG_1LE0RD_0LE1LF_1RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LG_1RE0LD_0RE1RF_1LB0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1374_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RF1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1374_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA0LD_1LC0LG_1LA1RE_0RB1LB_1LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1374_15 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_1LA1RA_1RF1RE_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1374_16 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RE_1RA1LD_0RC0LD_1LB1LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1374_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1374_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_0LF0RF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1374_19 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_0LE1LB_0RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1374_20 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LE_0LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1374_21 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1374_22 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LD0RC_0LE1LD_1RF1LA_1RC1LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1374_23 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LA_0LC0RD_1RD1LE_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1374_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_0LC1LB_0RB1RA_0RB1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_0RC1RB_0LB1LA_0LB1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
