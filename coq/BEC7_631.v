(* BEC7_631.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 631) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_00 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD---_1LE0LD_1LA0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_631_01 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RC_0RE1LF_1RC1LG_1LA---_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LF_1LE1RG_0LA1LD_1RB1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_631_03 : ~halts (TM_from_str "1RB0LC_1LA0LB_1RD0RG_1RE1RF_---0RF_1LC1RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RB_1LD0LG_1LE1LF_---0LF_1RC1LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_04 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD1LC_1RE0LF_0RE1RA_1LD---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_631_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC1LB_1RA0RF_0RG1RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC1RB_1LA0LF_0LG1LC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_631_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LC0LD_1RE0RF_1RE1LD_1LA1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RC0RD_1LE0LF_1LE1RD_1RA1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_07 : ~halts (TM_from_str "1RB0LD_0LC0LE_1LB0LD_1LA---_1RF1LE_0RG0RF_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_08 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LG0LE_1LF1LD_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_631_09 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_631_10 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RB1RA_1LA0RE_0LF---_1LG1LC_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_631_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1RC_1LE1RA_1LF0RB_1RG0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD1LC_1RE1LA_1RF0LB_1LG0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_631_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_631_13 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LE1LA_---0LB_1RF1LE_1RG0RF_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_631_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LD0LC_1RA1RE_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RD0RC_1LA1LE_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_631_15 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RB_1LE1LD_0LA1LF_1RA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_631_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_0LD1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_0RD1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_631_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RC1RF_1RB---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LC1LF_1LB---_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_631_18 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1LA0RF_0LA1LD_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LA_1RA0LF_0RA1RD_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_631_19 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1RB0RD_1LF1RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_631_20 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE0RG_1LB0RD_0LB1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE0LG_1RB0LD_0RB1RE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_631_21 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LB1RD_0LB0RD_1LG0LF_1LE---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_631_22 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1LC_0LA0RD_1LF0RG_1LC0LB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_631_23 : ~halts (TM_from_str "1RB0LE_1LB1LC_1RD0LC_0RD0RA_1LF---_1LG1LE_1RC0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_631_24 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1LG1LF_0RF0LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
