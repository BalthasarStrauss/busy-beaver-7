(* BEC7_502.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 502) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RF_1RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LF_1LB1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_01 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1LA0RF_0LG1LD_1RD1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LA_1RA0LF_0RG1RD_1LD1LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_502_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LB_0RE1LB_1LG1RF_0RB1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F B [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_502_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_1LG---_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_502_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LG1LF_1LC0RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_502_05 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RC_0LD0LE_0RF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LC_0RD0RE_0LF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LD_0RB1RA_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1LE1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LC_1RD1RA_1LA1LF_---1LA_0RB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_09 : ~halts (TM_from_str "1RB0LE_1LC1LA_---0LD_1LE1RA_1RF1LD_0LG0RF_1RE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_502_10 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LF1LA_1RE0LD_0RE0RB_---0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=01 *)
Lemma bec7_502_11 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0RG---_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1LE_1LF0LA_0LG---_0LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_502_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LG1LC_1LG1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RG1RC_1RG1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_502_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LG_1LE1LE_1LA1LC_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_502_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_0RE1LF_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_502_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1RE1LG_1LF1LA_0LA1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_502_16 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LA0RC_0LF1LC_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_17 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RF_1LA0RC_0LA0RF_1LG1RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD1LF_1RA0LC_0RA0LF_1RG1LD_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_502_18 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1RA---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_502_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_---1LF_1RC0LG_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_502_20 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE1LD_1LC0LD_1RB1RE_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LE1RD_1RC0RD_1LB1LE_1LF0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0RD_1RC1RE_1RC1RG_0LA1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0LD_1LC1LE_1LC1LG_0RA1RC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_502_22 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1RD_0LD1RC_1LA0RC_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1LD_0RD1LC_1RA0LC_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_502_23 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RG_1LF1RE_0RD0LG_0LA1LD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1LG_1RF1LE_0LD0RG_0RA1RD_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_502_24 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RG_1RE0RC_0LA1LB_0RG1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.
