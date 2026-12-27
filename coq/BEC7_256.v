(* BEC7_256.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 256) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RE1LD_0LB0LF_1RA1LE_0RG1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_256_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LD1LA_1LE0RB_1RA1LF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_256_02 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LE1LD_0LE0LG_0LF---_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LC1LE_0RF1LC_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_256_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE---_1LB0LG_1RA1LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_256_05 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD1RG_1LE---_1LG0LF_0LG0LG_1RA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_256_06 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1RA_0LE1LD_1LF0LE_1LG1LE_0RC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=01 *)
Lemma bec7_256_07 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RF0LE_0LG1LC_---0LE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A C [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_256_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1RA1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1LA1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_256_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_---0RF_0RG0RA_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_---0LF_0LG0LA_0LD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_10 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD1RC_1LE---_1LF0RE_0LF1LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD1LC_1RE---_1RF0LE_0RF1RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_256_11 : ~halts (TM_from_str "1RB0RC_0LA0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_256_12 : ~halts (TM_from_str "1RB0RC_1LA---_1LF0RD_1RE1RC_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RF0LD_1LE1LC_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_256_13 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RF0RD_1LE1RD_0LB0LE_1RA1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0LF0LD_1RE1LD_0RB0RE_1LA1LC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_256_14 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LG_0LE0LD_1RE0RF_1RC0RC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RG_0RE0RD_1LE0LF_1LC0LC_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_256_15 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1LE_1LG1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_256_16 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RF0LE_---1LC_0LG0LF_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_256_17 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RD1LC_1RA0LB_0RF0RE_0RG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_0LD1RC_1LA0RB_0LF0LE_0LG---_1RD0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_256_18 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LE0LD_1RA1LF_0RB0LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_256_19 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_1LF0RF_1LA0LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_256_20 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LG_1LF0RF_1LB0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_21 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1LF1RA_1RC1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_1RF1LA_1LC1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_256_22 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LE0LD_1LB1LD_1RF1LC_1RB0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_23 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LG_1LC---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_256_24 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RC_1RD1LA_1LF1RE_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1LC_1LD1RA_1RF1LE_1RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
