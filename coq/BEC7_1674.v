(* BEC7_1674.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1674) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LF_1RD1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1674_01 : ~halts (TM_from_str "1RB1LA_1RC1RC_0LD0RE_---1RE_0RF1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0RD0LE_---1LE_0LF1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1674_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RC_1LE0RG_0LE0LA_---0RC_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LC_1RE0LG_0RE0RA_---0LC_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1674_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LD_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD0RD_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1674_04 : ~halts (TM_from_str "1RB1LB_0LC1LE_1LA1LD_0LB---_1RF1LE_0RG0RF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1674_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE0RG_1LF0RE_0LF1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE0LG_1RF0LE_0RF1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1674_06 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0LD_1RG0RE_1RF1RD_---0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0RD_1LG0LE_1LF1LD_---0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1674_07 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RE_0RF---_1RC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1674_08 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_1LE---_1LA1LA_1RB0RF_1LC0LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_09 : ~halts (TM_from_str "1RB1LC_0LC1LE_1RD0LB_1RE1RF_1LC0RD_1RE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1LD0RB_1LE1LF_1RC0LD_1LE1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1674_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD1LF_1LE---_0RC1LD_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1674_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_1RF1RB_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_12 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RG_1LE0LA_0RF---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1674_13 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1674_14 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1674_15 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1674_16 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0LF_0RB0LG_1RD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1674_17 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LC1RD_1LA0RE_1RF1LB_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RC1LD_1RA0LE_1LF1RB_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_18 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RF_1LE1RF_0LA0LE_1RD0LG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LF_1RE1LF_0RA0RE_1LD0RG_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1674_19 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RC_0RE0LA_1RF---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_0LD0LC_0LE0RA_1LF---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_20 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_---1LE_1LA0RD_1LB0LF_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1674_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LA1RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1674_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RB_0RF0LE_1LA0LE_0RG1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LB_0LF0RE_1RA0RE_0LG1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1674_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0LD_0LE1RB_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1674_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RG_0LA1LE_0LD1LF_1RB1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.
