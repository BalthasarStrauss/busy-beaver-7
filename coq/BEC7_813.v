(* BEC7_813.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 813) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_813_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_0RE0LG_0RB1LA_0LA---_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_813_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RG0RE_0RD1RF_1LF1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LG0LE_0LD1LF_1RF1LB_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F C (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_813_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_03 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LF_1LA0LC_0RB1RA_0LG---_1RD1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_813_04 : ~halts (TM_from_str "1RB0LD_1LC0LB_1RD1RA_1LE0RD_1LF---_0LG0LA_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_---1RE_1LF1LG_1LA0LG_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_813_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RG_0LF1LE_---1LC_1LB0RA_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD0RF_1RF0LE_1LG1LC_1RC1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD0LF_1LF0RE_1RG1RC_1LC1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_08 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LC1LG_1LA0LE_0RB0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_813_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA1LG_0RB0LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE---_1LB0RG_0LB1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE---_1RB0LG_0RB1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LE_0RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RE_0LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC0LF_1RG---_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_813_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_0LD1LA_1RF1RC_1RG---_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LB_0RD1RA_1LF1LC_1LG---_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_813_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LE1RF_1RB0LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RE1LF_1LB0RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_813_17 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LE---_1LG0LF_0RD0LA_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_813_18 : ~halts (TM_from_str "1RB0LE_1LC0LB_1LD1LB_1RA---_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=0011 *)
Lemma bec7_813_19 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RG_---1RE_0LA1RF_1LA0RC_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD0LG_---1LE_0RA1LF_1RA0LC_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G A E [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_813_20 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_1LB0LE_0LG0LD_0RC0RA_0RC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_813_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_1RG0LE_---1LF_1LA0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_813_22 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RD_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_813_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_1LE0RD_0LE0LA_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LG_1RE0LD_0RE0RA_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
