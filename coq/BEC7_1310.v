(* BEC7_1310.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1310) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1310_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE0LD_0LB1RC_1RG0RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE0RD_0RB1LC_1LG0LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1310_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0RD_1LE1RD_1LF0LE_0LC1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0LD_1RE1LD_1RF0RE_0RC1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1310_02 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1RC_0RE0LD_1RF1RA_0LB0RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD1LC_0LE0RD_1LF1LA_0RB0LA_0RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1310_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1RF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1310_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LF1RD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RF1LD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1310_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RF_1RG1RF_0RD0LB_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1310_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_1LE0RE_1RF1LC_1RG0LD_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LG0RD_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1310_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1LC0LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1310_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_0RD0RE_1LF1RE_1LA0LG_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=1 *)
Lemma bec7_1310_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LD_0RA1LB_0RF0RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RD_0LA1RB_0LF0LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G D [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1310_10 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_1LF0LB_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_1RF0RB_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1310_11 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG1LB_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1310_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_0RB1RE_1LF1RE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_0LB1LE_1RF1LE_1RG0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1310_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RE_0LF1RE_0RB1LF_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LE_0RF1LE_0LB1RF_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1310_14 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1LE0RD_0LE0LF_1RA1RD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1RE0LD_0RE0RF_1LA1LD_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1310_15 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RD_0RA1RE_1LG0RF_0RE1RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LD_0LA1LE_1RG0LF_0LE1LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1310_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1RG1LF_0LD0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1310_17 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1310_18 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1310_19 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RG_1LF0LE_1LF1LA_1LB0LC_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1310_20 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0RE0LD_1RF0LB_0LE0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0LE0RD_1LF0RB_0RE0LG_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1310_21 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RB_1RF0LE_0LD1RC_1RA0RE_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LB_1LF0RE_0RD1LC_1LA0LE_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1310_22 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RC_0LE0LD_0RF0LG_1RG1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LC_0RE0RD_0LF0RG_1LG1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1310_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD0RF_0LG1RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD0LF_0RG1LA_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1310_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RG0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LG0LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
