(* BEC7_1409.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1409) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1409_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1RG1LF_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1409_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_0LE0LD_1RE0RB_1LA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LG_0RE0RD_1LE0LB_1RA1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1409_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RG_1RE1RD_1LA0RD_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LG_1LE1LD_1RA0LD_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1409_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1RD_0RB0RA_1LA1LF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1409_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_0RD1LA_1RB0RE_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1LE0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_06 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_1LE---_0LA0LB_1LC1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1409_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD---_1LE0RG_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD---_1RE0LG_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1409_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1409_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA1LD_0RE1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1409_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LC_1LB1RE_---1RF_1LE0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RC_1RB1LE_---1LF_1RE0LG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RG_1LE0RD_0LE0LA_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LG_1RE0LD_0RE0RA_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1409_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1RC_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1409_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD---_0RE0RC_1LA0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD---_0LE0LC_1RA0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_1LE0RD_0LE0LA_1LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LB_1RE0LD_0RE0RA_1RA1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1409_16 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RE_1LE---_1LA1RF_1RE1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LE_1RE---_1RA1LF_1LE1RB_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1409_17 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE1LD_0LB1LA_1RF1LB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1409_18 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1LC_0LB0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1409_19 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LC_0LE0RD_1RC1LF_0LE0LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=1 *)
Lemma bec7_1409_20 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LE1LD_0LB0RF_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1409_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1409_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0RB1RD_---1LF_1LG0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1409_23 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1409_24 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LA1LD_1LA0RE_1RD1RF_---1RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0RA1RD_1RA0LE_1LD1LF_---1LD_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
