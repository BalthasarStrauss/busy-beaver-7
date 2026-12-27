(* BEC7_086.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 86) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_086_00 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_086_01 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD1LC_1RE0RD_0LA1RF_1RD0LB_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_086_02 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1RA0LF_1LA0LE_0LG1RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_086_03 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RF0RD_0LE0LG_1LA0LD_1RA---_1RF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_086_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LD0LF_0RE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_086_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_1LG---_1RB1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_086_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RC_0RA0LD_1LF0RB_1LB1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LC_0LA0RD_1RF0LB_1RB1LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_086_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RE_0LA0LF_1RC0LE_0RG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LE_0RA0RF_1LC0RE_0LG0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_086_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LG_1LD0LA_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_086_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LG0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_086_10 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LA_1LB0RC_0LB1LF_0LB0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_086_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LC_0LE1LD_1RA0LA_1LE1LG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_086_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_0LE---_1RF1LC_1LA0LC_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_086_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0RF1LC_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_086_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LA_1LD0LE_0LF0LG_1LA---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_086_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA1LE_---0RC_1LA0LG_0RE0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_086_16 : ~halts (TM_from_str "1RB1LF_1LC---_0LF1LD_1RE1LD_1RC0RE_0LA0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_086_17 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD1RC_1LE1RD_0LA0LE_---1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0LD1LC_1RE1LD_0RA0RE_---1RA_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_086_18 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LE_0LC0RG_---1LA_0LB0LA_0RD1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_086_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RF_1RE0RF_1LF---_1LA0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_086_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1LD_0LF1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_086_21 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RC_1LE1LF_0LG0LD_0LA1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_086_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD---_1LE1RG_1LA0LE_1LA0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD---_1RE1LG_1RA0RE_1RA0LG_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_086_23 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_086_24 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LG1LD_0RE1LB_---0LF_1RA0RB_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
