(* BEC7_677.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 677) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_677_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RG_1RF1RG_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_677_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LG1RD_1RE1RF_1LF1RE_0RB0LF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RG1LD_1LE1LF_1RF1LE_0LB0RF_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_03 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1LG1LE_1RF0LE_0RF0RD_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_677_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_1RB1LF_1RB0RE_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_677_05 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1LC_1LE0RF_1RF0LB_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_677_06 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LD_1LA1LG_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_677_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RA_0RE1RD_0RF1RD_1LA1RA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LA_0LE1LD_0LF1LD_1RA1LA_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=111 *)
Lemma bec7_677_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RA_1RE1LD_1LF0LG_1RC0LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_09 : ~halts (TM_from_str "1RB---_0RC1LC_1LA0LD_1LE0LB_1RF1LE_1RG0RF_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_677_10 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LG_0LE0RD_0LF1RE_1RB1LA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_677_11 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1LE0LD_0RF1RC_1RA1RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_1RE0RD_0LF1LC_1LA1LG_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG0RF_1LG1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG0LF_1RG1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_677_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_1LE0LD_0LF0RB_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_677_15 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_1LC1RF_0RA0RB_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_0LA0LB_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_677_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RC_1LG0RF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_677_17 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0LD_1LB1LE_0LB1RF_0LA0RG_1RG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_677_18 : ~halts (TM_from_str "1RB---_1LC1RA_0RG1RD_0RC1RE_1LF1RE_1LD0LF_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LG1LD_0LC1LE_1RF1LE_1RD0RF_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_677_19 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0LD_0LB0LC_1LF1RG_0RE1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RE0RD_0RB0RC_1RF1LG_0LE1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_677_20 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LC0LC_0RF0RE_1RG1RC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RC0RC_0LF0LE_1LG1LC_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_677_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_677_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RG_0RF1LE_1LD1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LG_0LF1RE_1RD1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_677_24 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RA0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LA0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
