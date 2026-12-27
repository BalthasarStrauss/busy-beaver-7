(* BEC7_1888.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1888) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1888_00 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RB0LD_0RE0LC_1RF0RG_1RB1RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LB0RD_0LE0RC_1LF0LG_1LB1LD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1888_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1RA0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1888_02 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1RC_1LA0LD_0RF0RG_1RA1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD1LC_1RA0RD_0LF0LG_1LA1LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1888_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LG1RD_1RC1LE_0RB1RF_---0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RG1LD_1LC1RE_0LB1LF_---0LC_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1888_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LG1LF_0LE1LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1888_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF0LA_0LC---_1LB0LG_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1888_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1888_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_0LE0RD_1LF1RF_0LA0LG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1888_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LG_0LB1LA_0RF---_0RC0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1888_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LE1RC_0LF0LF_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1888_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LE_1LF1LD_0LG1RD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1888_11 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RD_1LF1RC_---0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1888_12 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RG1LD_1LE0LF_0LF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1888_13 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_1LE1RD_0RA0LE_1RG0RF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_1RE1LD_0LA0RE_1LG0LF_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1888_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1888_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1888_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_0RE1LE_0LF0RC_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1888_17 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1RG_1RC1LE_1LA---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1888_18 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA1LG_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1888_19 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RD_1LE0RG_1RB0LE_---1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LD_1RE0LG_1LB0RE_---1LG_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1888_20 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RE1RD_0RC0RG_1LF1RE_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB0LC_1LE1LD_0LC0LG_1RF1LE_0RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1888_21 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_1LC0RE_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_1RC0LE_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1888_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1LA_1RA1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1888_23 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1LC0LF_0LG0LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1888_24 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LE1RD_0RB0RD_0LG1LF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
