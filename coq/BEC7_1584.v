(* BEC7_1584.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1584) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1584_00 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD---_1LE0LF_1RG1LF_0LD0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1584_01 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0RF_1LE1RD_0RB0LE_1RG1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LA_1RD0LF_1RE1LD_0LB0RE_1LG1LC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1584_02 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD1RC_1LA0LD_0RF1RB_0RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_1RD1LC_1RA0RD_0LF1LB_0LG1LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1584_03 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1584_04 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_0RF1RD_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_0LF1LD_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1584_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LB1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RB1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1584_06 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1RD_---1RC_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1LD_---1LC_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1584_07 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0LG0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1584_08 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_1RF0LE_---1LC_0LF0LG_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1584_09 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RG_1LE1RB_1LF1RG_0LA0LF_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0LD0LG_1RE1LB_1RF1LG_0RA0RF_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1584_10 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD0RE_1LE1RG_1LF0LA_0LB---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD0LE_1RE1LG_1RF0RA_0RB---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1584_11 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_1LE1LF_1RB0LE_1RG0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_1RE1RF_1LB0RE_1LG0LE_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1584_12 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RD_1LE1RG_0LF0LE_0RG1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LD_1RE1LG_0RF0RE_0LG1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1584_13 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_1RE1LG_1RC0RF_0LG1RE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_1LE1RG_1LC0LF_0RG1LE_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=011 *)
Lemma bec7_1584_14 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD1LB_1LE0RE_1RA1RD_0LG---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD1RB_1RE0LE_1LA1LD_0RG---_0RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1584_15 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1584_16 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG0RF_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG0LF_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1584_17 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LE0LF_1LB0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1584_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RA_1RE0LD_0RB1RE_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LA_1LE0RD_0LB1LE_---1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1584_19 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_1LF1LE_1RG0LD_0LE---_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1584_20 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RG_0RF1LE_0LD0LE_1RB---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LG_0LF1RE_0RD0RE_1LB---_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1584_21 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LA0LG_0RE1RD_1LF0RE_0LF0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RA0RG_0LE1LD_1RF0LE_0RF0RC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1584_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1584_23 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_---1LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1584_24 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_1RE1LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
