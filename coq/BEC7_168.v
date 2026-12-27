(* BEC7_168.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 168) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_168_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_168_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0LE_1LA0RD_1RF0LG_1LA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_168_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LE_---0LC_1LA0RG_1LF1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RE_---0RC_1RA0LG_1RF1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_168_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RD1RC_0LE0RB_1LA1LE_0LG0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_04 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RE_1LE0RG_0RB0LA_0LF1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LE_1RE0LG_0LB0RA_0RF1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_168_05 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RD0LC_0RD1RE_1LF0RE_1LG---_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_168_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0LD_1LA1LG_0RB1RA_1LG---_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RD0LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_168_08 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RE1RA_---1RE_0LB1RG_1LB0LA_1RE0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_168_09 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LG_1RF1LE_0RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_168_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_168_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_168_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_0LF1LE_1LA---_1LB0RA_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_168_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_---1LE_1LF1LG_1RC1LE_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RC1RF_1RB---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LC1LF_1LB---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG1RF_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG1LF_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_16 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1LA0RF_0LG1LD_1RD1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LA_1RA0LF_0RG1RD_1LD1LC_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_168_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA0RG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LG_1LA0LE_0RB0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_168_19 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LF_1LA1LE_1RC0LD_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_20 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1LG_0LA0RD_1LF1LB_1RB0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LE_0RG1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RE_0LG1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_168_22 : ~halts (TM_from_str "1RB0LE_1LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_168_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LB_1LA0RG_0RB1RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_168_24 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1LA_0RD0RF_1RG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1RA_0LD0LF_1LG---_0RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
