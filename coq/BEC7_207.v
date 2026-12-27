(* BEC7_207.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 207) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_207_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_0RE0LC_1RA1RA_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_0LE0RC_1LA1LA_1LD0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_207_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0LB_1LE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_207_02 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RG1LD_0RE1RD_1LF0RD_0LF1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LG1RD_0LE1LD_1RF0LD_0RF1RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_207_03 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LG_1RF---_0RA1RE_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RG_1LF---_0LA1LE_1RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_207_04 : ~halts (TM_from_str "1RB0RC_1LC1RC_---1RD_1LF0RE_0RD1LA_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LC_---1LD_1RF0LE_0LD1RA_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_207_05 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_1RB0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_207_06 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RA1LC_0RE1RD_1RF0RG_1LB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LA1RC_0LE1LD_1LF0LG_1RB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_207_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA1LD_1LA1LF_0RB1RA_0LC0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_207_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_1RE0RE_0RF0LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_1LE0LE_0LF0RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_207_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LB_1RE0LD_0RB1RE_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RB_1LE0RD_0LB1LE_---1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=110 *)
Lemma bec7_207_10 : ~halts (TM_from_str "1RB0RD_1RC---_0LD0LD_0RE1LD_1RG1RF_1RA0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RD0RD_0LE1RD_1LG1LF_1LA0RG_1RF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1;0] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=110 *)
Lemma bec7_207_11 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RG_0RE1LD_1RG1RF_1RA0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RD1LG_0LE1RD_1LG1LF_1LA0RG_1RF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [1] [1;1;0] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_207_12 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RG_0RF1LE_---0LF_0LG0LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LG_0LF1RE_---0RF_0RG0RE_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E G [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_207_13 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE0LF_1RB0LE_1RG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE0RF_1LB0RE_1LG0LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_207_14 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1RD_1LE1RC_1LF1RG_0RD0LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD1LD_1RE1LC_1RF1LG_0LD0RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_207_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RE0LD_1LC0LD_1RA0RF_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LE0RD_1RC0RD_1LA0LF_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_207_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LG_1RA1RF_0RA---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RG_1LA1LF_0LA---_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_207_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1LF---_0RG0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1RF---_0LG0RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_207_18 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RC1LB_---0RE_0LF0RA_1LF0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_207_19 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RG_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LG_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_207_20 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_207_21 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_207_22 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_207_23 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RF1LD_0LE1LD_1RC0LB_1LG0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_207_24 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RD_1RC0LE_0RA0LD_0LG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1LD_1LC0RE_0LA0RD_0RG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D E [1] [0] [1;0] [1;1] 5000%N. Qed.
