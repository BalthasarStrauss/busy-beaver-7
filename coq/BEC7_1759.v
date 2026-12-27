(* BEC7_1759.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1759) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1759_00 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RC0RA_1RE0LF_1RB0LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1759_01 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_0LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_0RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1759_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_1RF0LD_1LA1LB_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1759_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LG_1LF0RF_1LA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1759_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1759_05 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RG1LE_1RC0LE_0RC1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LG1RE_1LC0RE_0LC1LA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1759_06 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1RA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1759_07 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_1LE1RA_1LF0LA_1RG0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LF_1RE1LA_1RF0RA_1LG0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1759_08 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1LG_1RD0RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1RG_1LD0LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1759_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_0RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1759_10 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RE_1LB1RD_1RF0RF_1RD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LE_1RB1LD_1LF0LF_1LD1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1759_11 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1RC_1LE1RA_1LF1RD_0RD0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD1LC_1RE1LA_1RF1LD_0LD0RG_1RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1759_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_1LA1LB_1LG0RF_1RC---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1LD_1RA1RB_1RG0LF_1LC---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1759_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC0RG_1RF0RD_0RA1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC0LG_1LF0LD_0LA1RE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1759_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LC0LD_1RA1RB_---1RF_0RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RC0RD_1LA1LB_---1LF_0LG1LF_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1759_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF---_0LG1RG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF---_0RG1LG_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1759_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_1RC0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_1LC0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1759_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RA0RF_1RG1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LA0LF_1LG1LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1759_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RA---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LA---_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1759_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_---1RE_1RF0LA_0RG0LD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_---1LE_1LF0RA_0LG0RD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=001 *)
Lemma bec7_1759_20 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RA_1LE0LD_0LF0RG_1RG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LA_1RE0RD_0RF0LG_1LG---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1759_21 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RA_0LD0LA_0LB1RE_0RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1LA_0RD0RA_0RB1LE_0LG---_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1759_22 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LC_1LE1LG_1RA0LD_0RA1RE_1LE1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1759_23 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LE_1LC---_1RE1RB_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1RE_1RC---_1LE1LB_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1759_24 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE1RF_0LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE1LF_0RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
