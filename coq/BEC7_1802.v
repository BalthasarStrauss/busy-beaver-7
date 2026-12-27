(* BEC7_1802.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1802) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1802_00 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RC_1RE0RF_0RA0RF_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LC_1LE0LF_0LA0LF_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1802_01 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RD_---1LF_1LC1RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LD_---1RF_1RC1LG_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1802_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_---0RF_1RG0RF_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RD1LE_1RA1LD_---0LF_1LG0LF_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1802_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE---_1LE1LA_1RG0LC_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE---_1RE1RA_1LG0RC_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LE0RF_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RE0LF_1RG0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0LF_---1RG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0RF_---1LG_0LG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_0RG1RF_0LF0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_0LG1LF_0RF0LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_---1RF_1LD0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_---1LF_1RD0LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RG0RD_1RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LG0LD_1LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_0LG0RD_---1LA_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_0RG0LD_---1RA_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1802_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_1LD0RF_1LB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_1RD0LF_1RB0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1802_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0LF_1RB0RF_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0RF_1LB0LF_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1802_12 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB1RF_1RG0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB1LF_1LG0RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1802_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RG_0RE0RG_1LF1RA_1LA1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LG_0LE0LG_1RF1LA_1RA1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=01 *)
Lemma bec7_1802_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA1RG_1LE0RB_---0LD_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA1LG_1RE0LB_---0RD_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0LB_0RG1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0RB_0LG1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1802_16 : ~halts (TM_from_str "1RB0LA_1LC---_0RF1LD_0RD0LE_0RB1LA_1RG1RF_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LF1RD_0LD0RE_0LB1RA_1LG1LF_1RE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1802_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1LE_0RE1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1RE_0LE1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1802_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1802_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0LC1RE_1LF0RC_1RB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0RC1LE_1RF0LC_1LB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1802_20 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0LD_0LC0RF_1RC1RB_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0RD_0RC0LF_1LC1LB_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1802_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RG_1RG0RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LG_1LG0LG_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1802_22 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1RF1RC_1LF---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1LF1LC_1RF---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1802_23 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1LG_0LE0RD_0LA0LF_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1802_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LC0LD_1LE0LG_1RF1LE_0RA0RF_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
