(* BEC7_816.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 816) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_816_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1RE1LC_0LF---_1RA1LG_1LF1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_816_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD---_1LE0LF_1LA1LF_1RD0LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_816_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_0LE1LF_1LF---_1LG0LF_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_816_03 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_0RC1LE_0LG0LF_1LD0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_0LC1RE_0RG0RF_1RD0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_816_04 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1LF_1LE1RD_0RC0LE_0RG1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1RF_1RE1LD_0LC0RE_0LG1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_816_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD---_1RF1LE_1LD0LE_0RB0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD---_1LF1RE_1RD0RE_0LB0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_816_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0RG_1LE0LD_1LF1LD_1LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0LG_1RE0RD_1RF1RD_1RA0LB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_816_07 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD0RG_1LE0LE_1LA0LD_0RF0RA_---1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_816_08 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RA_1RE0RA_1LF1RE_0RG0LF_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LA_1LE0LA_1RF1LE_0LG0RF_1RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_816_09 : ~halts (TM_from_str "1RB0RC_0RC1RE_1LD1RC_1LA0LD_0RF0RG_0LA1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LE_1RD1LC_1RA0RD_0LF0LG_0RA1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_816_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LG1RD_1RG1LE_1LB0LF_0LE---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1RG1LD_1LG1RE_1RB0RF_0RE---_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_816_11 : ~halts (TM_from_str "1RB0RC_1LC0RB_0RF1LD_1LE1RD_1LA0LC_---0RG_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_816_12 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB0LG_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_816_13 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1RG_1LE1RD_0LF0LE_1RB1LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD1LG_1RE1LD_0RF0RE_1LB1RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_816_14 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_816_15 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_0RF0LE_0LA1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_0LF0RE_0RA1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_816_16 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LE1LD_0LE---_0RB0LA_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_816_17 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE0RF_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE0LF_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_816_18 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LD_1LF1LA_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_816_19 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LA---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0RA---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_816_20 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_816_21 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA---_0RF0LE_1LD0LD_1LE1RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA---_0LF0RE_1RD0RD_1RE1LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_816_22 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RD1LB_1RA1LF_1LF0RA_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_816_23 : ~halts (TM_from_str "1RB0RE_0LC0RB_0LD1LC_0RE0LE_1RA1LF_1LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_816_24 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LD_0LB1LG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
