(* BEC7_1296.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1296) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1296_00 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_0LD1LA_1RE1RF_1LG0RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_0RD1RA_1LE1LF_1RG0LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_01 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RB_0RE0LD_1LC1RE_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LB_0LE0RD_1RC1LE_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1296_02 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD1LE_1RA1LE_1LC---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA1LB_1LG1RE_1RD0RF_0RE1RA_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1296_04 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RB0RE_1LG---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1296_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1RE0RA_---1RF_1LG0RF_0RD1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1296_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1RD_0RB1RE_0RF0RE_1LD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG1LD_0LB1LE_0LF0LE_1RD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_07 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1296_08 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LE_1LE0LF_1LA1LC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_09 : ~halts (TM_from_str "1RB0LC_1RC1LG_0RD0RC_0LE0LA_0LF---_1LD1RG_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1296_10 : ~halts (TM_from_str "1RB0LD_0LC1LE_0LA1RD_1LA1LG_1RF1LE_0RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1296_11 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD0RG_1LE0RD_0LE1LF_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD0LG_1RE0LD_0RE1RF_1LB0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1296_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_1LG0LE_1RF1LE_0RB0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1296_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1RC_0RE0LD_1LF1RA_0LC---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1LC_0LE0RD_1RF1LA_0RC---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1296_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE1LG_1LA1LE_1LA0RF_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1296_15 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RE_0LA1LC_1RC1RF_1RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LE_0RA1RC_1LC1LF_1LC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1LF_1RB1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1RF_1LB1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_17 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RF_1LA0RG_0LA1LD_1RB---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LF_1RA0LG_0RA1RD_1LB---_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1296_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1RG_1LA1LE_0RB1RA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1296_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1RA1LB_1LA0RG_0RB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1296_20 : ~halts (TM_from_str "1RB0LE_0LC1RC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1296_21 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LG1LF_1LC0LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1296_22 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LG1LF_1LC0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1296_23 : ~halts (TM_from_str "1RB0LE_1LB1LC_1RD0RC_0LB1LA_1RF0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1296_24 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_0LC1LG_0RB1RF_1RB1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_0RC1RG_0LB1LF_1LB1LE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.
