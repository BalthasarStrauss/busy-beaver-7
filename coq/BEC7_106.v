(* BEC7_106.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 106) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_106_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---0LC_1RF0RE_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---0RC_1LF0LE_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_106_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RF0LE_0RG---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LF0RE_0LG---_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_1RG0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_106_03 : ~halts (TM_from_str "1RB1LE_1LC0LD_0LE1LD_0LB0RG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_106_04 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LC0LD_0LE0RG_0RF1LD_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RC0RD_0RE0LG_0LF1RD_1LD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_05 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD1LB_1LA0RD_1LF1RE_---0LG_1RC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_106_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_1LG0LA_1LF0LA_0LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_106_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF---_0LG0LF_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_106_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LG0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_106_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1LF0LE_0LA1LC_1RG1LD_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G B [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_106_11 : ~halts (TM_from_str "1RB1LF_0LC1LA_---1LD_1LE1RB_1RF0LD_1LC0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_106_12 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_1LE0LB_1RB---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA0RC_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1LC1LD_1RB0LF_1LA1RG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_106_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_1RE0LE_0LA1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_106_16 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1RG_1LE0RF_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD1LG_1RE0LF_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_106_17 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RB_1LE1RC_0LG1RA_0RE0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LB_1RE1LC_0RG1LA_0LE0RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_106_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1RA1LD_0RB0LD_1RB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_106_19 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD1RC_0RE0LD_1LC1RB_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD1LC_0LE0RD_1RC1LB_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_106_20 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE0LD_0RB---_1RF0LC_1LB0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_106_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LA1RF_0RG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RA1LF_0LG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_106_22 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LB1RD_1RC0RE_1RD0RD_1LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RB1LD_1LC0LE_1LD0LD_1RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_106_23 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0RB_0RE0RD_1RF0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_---0LB_0LE0LD_1LF0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_106_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_1RB0RE_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_1LB0LE_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
