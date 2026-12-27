(* BEC7_237.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 237) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_237_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD1LA_1RE1LG_1LF0RE_0LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_237_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LA1LC_0LG1LF_1RF1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RA1RC_0RG1RF_1LF1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_237_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0RG_0LF1LE_0LB---_1LB0RA_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_237_03 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_237_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LA0RF_0LG1LE_1LB0LE_0RC1LC_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_237_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_0RG1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_0LG1LB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_237_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LG1LC_1RC1RA_1RC1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RG1RC_1LC1LA_1LC1LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_237_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_0LC1LE_1LC0LG_1LA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_237_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RE_0LA1LD_1RF0RB_1LE---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD0LE_0RA1RD_1LF0LB_1RE---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_237_09 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_0LG0LF_0RF1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_237_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD0LB_1LA0RF_1LC1LE_0RD0RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_237_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LE0RG_0LA1LE_1RC1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RE0LG_0RA1RE_1LC1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_237_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1LE1LB_1LA0RG_0RB1RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_237_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE---_1LA1LC_0RG1RA_0RA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_237_14 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_0RD1LA_0LF1LG_1RD0LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_237_15 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_237_16 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LB---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_237_17 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LE1LD_1RE0LD_0RE1LA_1LG---_0RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_237_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LA_1RE1LD_0LC0RE_1RD0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_237_19 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LD_1RE1LF_1LD---_1LA1LC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_237_20 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LF_0LB0RD_0LC1RG_1LA---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_237_21 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RA_0LC---_0LA0RE_1LG1LF_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_237_22 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0RC_1LE1RD_1RF1LA_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_237_23 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RC_1LE0LD_0RF0LG_1RA1RE_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LC_1RE0RD_0LF0RG_1LA1LE_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_237_24 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LB_1RE1RD_1LC0RF_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RB_1LE1LD_1RC0LF_1LF0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.
