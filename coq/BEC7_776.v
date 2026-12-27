(* BEC7_776.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 776) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_776_00 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1LE_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_776_01 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD---_1LA0RE_0RA1RF_1RD1RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD---_1RA0LE_0LA1LF_1LD1LE_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_776_02 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_---1LE_1RB0LE_0RA1RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LF_1RD1LC_---1RE_1LB0RE_0LA1LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_776_03 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_0LA1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_0RA1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_776_04 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RD0RE_1LG0RF_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LD0LE_1RG0LF_1LG1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_776_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_0LA1RF_---1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_0RA1LF_---1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_776_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RC0LD_0LC0RE_1RF1RA_1LG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LC0RD_0RC0LE_1LF1LA_1RG---_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_776_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1LC_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_776_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_776_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG1LB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_776_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LA1LD_1RB0LD_0RA1RF_1LA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RA1RD_1LB0RD_0LA1LF_1RA0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_776_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1LA1RF_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1RA1LF_0RF0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_776_12 : ~halts (TM_from_str "1RB1RB_1LC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_776_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE0LA_---1RF_1RD0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE0RA_---1LF_1LD0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_776_14 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RA_0LD1LE_1RE1RF_0RA0RG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LA_0RD1RE_1LE1LF_0LA0LG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_776_15 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RC_0LD1LA_0RG0RF_1LA---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LC_0RD1RA_0LG0LF_1RA---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_776_16 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RC_0RE0LD_0LC1RF_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD1LC_0LE0RD_0RC1LF_0LG---_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_776_17 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_776_18 : ~halts (TM_from_str "1RB1RC_1RC1RE_0RD1RD_1LE0LE_1RF0LD_1LA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_776_19 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RG1LD_1RA0LE_1LC0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_776_20 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LC0LA_1LE0RG_0LE0LF_---1LB_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LG_1RC0RA_1RE0LG_0RE0RF_---1RB_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_776_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1LD_1LC0LB_1RF1LE_0RA0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_776_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1LE_1RA0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1RE_1LA0LF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_776_23 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RG_1LE0RC_0LF1LG_0LE0LA_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LG_1RE0LC_0RF1RG_0RE0RA_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_776_24 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RF_1LA1LD_1LB0LE_0RC1RG_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
