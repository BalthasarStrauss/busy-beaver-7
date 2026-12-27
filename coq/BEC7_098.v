(* BEC7_098.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 98) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_00 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RF0LE_0LG1LC_---1LA_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_01 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LD_1RA1LC_1RB1LF_0LG0LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LD_1LE1LC_1LF1RC_1RA1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_0RE0RG_1RF---_0RD0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_0LE0LG_1LF---_0LD0RG_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_098_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LG_1LB0RF_1RE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RG_1RB0LF_1LE0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LG_0RB0RF_1RE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RG_0LB0LF_1LE0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_098_06 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RF_---1LE_0LE0LA_0LB1RG_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LF_---1RE_0RE0RA_0RB1LG_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_098_07 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1LA_1LE1RD_1RB0LE_---1RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1RA_1RE1LD_1LB0RE_---1LG_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_098_08 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_1RC0RA_0LF1LA_1RE1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1LD_1LC0LA_0RF1RA_1LE1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_098_09 : ~halts (TM_from_str "1RB0RC_0LC0RB_0RA1LD_0LE---_1LF0LE_1RG1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_10 : ~halts (TM_from_str "1RB0RC_1LA0LE_---1LD_1LE1RG_0LB0RF_1RD1RC_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_---1RD_1RE1LG_0RB0LF_1LD1LC_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_098_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RE1RF_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LE1LF_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_098_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD1RA_1LE---_1LF1RE_0LG0LF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LD1LA_1RE---_1RF1LE_0RG0RF_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_098_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_1RA0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_1LA0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1LC0LC_0RD0LF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1RC0RC_0LD0RF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_098_15 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RA1RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA1LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_098_16 : ~halts (TM_from_str "1RB0RD_0LC---_1RG1RD_1LE0RC_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LG1LD_1RE0LC_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_098_17 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_098_18 : ~halts (TM_from_str "1RB0RD_0RC---_1LC1LD_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RC1RD_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_098_19 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_1LE0LF_1RB0LE_1RG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_1RE0RF_1LB0RE_1LG0LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_098_20 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_1LE1LF_1RB0LE_1RG0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_1RE1RF_1LB0RE_1LG0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_098_21 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RF_1RC0LE_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LF_1LC0RE_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_098_22 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_098_23 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0LC1LB_1RF0RB_0RA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_0RC1RB_1LF0LB_0LA1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_098_24 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LB_0LE0RA_1LE0LF_1LB0LE_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.
