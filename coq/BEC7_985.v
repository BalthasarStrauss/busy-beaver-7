(* BEC7_985.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 985) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_985_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE1RD_0RB1RC_0RA0LF_0LD0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE1LD_0LB1LC_0LA0RF_0RD0RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_985_01 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_1LF0LE_0LG1LC_0RG---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_02 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1LD_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD1RD_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_985_03 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RE_1LE1RG_1LF0RC_0LB---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LE_1RE1LG_1RF0LC_0RB---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_985_04 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LE1LD_0LE---_0RB0LA_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_985_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_0RA1LB_---1LE_0RE0LF_1RA1LF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_985_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RA1LB_0LE0RA_1LF---_1LE0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_985_07 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE---_0RF1LE_1RA1RG_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE---_0LF1RE_1LA1LG_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_08 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF1LA_1LE0RD_0LE1LA_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF1RA_1RE0LD_0RE1RA_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_09 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0LD_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA0RD_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_985_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RD_0RA1RB_1LB1LF_1LB1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0100 *)
Lemma bec7_985_11 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_1LE0LB_1LF0RF_1LB0LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1;0;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_985_12 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RB1LE_1RC0LE_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LB1RE_1LC0RE_0LG1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD0RF_1LE1RD_0LA0LE_1LA1RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD0LF_1RE1LD_0RA0RE_1RA1LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_985_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RB_---1LE_0LF0LF_0LE1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LB_---1RE_0RF0RF_0RE1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_985_15 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_0RC1LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_985_16 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1LC_1RB1LF_1RB0RA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_985_17 : ~halts (TM_from_str "1RB0RE_0RC1RB_0LD1RD_1RE1RA_1LF0RG_---1LG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_0RD1LD_1LE1LA_1RF0LG_---1RG_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_18 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LA1RG_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RA1LG_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_985_19 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_985_20 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LC_1RF0RG_0RA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RC_1LF0LG_0LA0LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_985_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LD_1LE0RF_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RD_1RE0LF_1RA0LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_985_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1RG1LF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1LG1RF_0RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_985_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD0RF_0RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD0LF_0LG0RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_985_24 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF0LD_0RE1LG_0LC0RA_1RE1LC_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
