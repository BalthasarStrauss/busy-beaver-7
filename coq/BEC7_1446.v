(* BEC7_1446.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1446) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1LE0RG_1RG0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1RE0LG_1LG0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1446_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0RE0LF_1RB1LE_1LE0LG_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1446_02 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LC_1RD1RE_0RF0RE_1LG1RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1446_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LA1LD_0LE0RF_1LC0LD_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_04 : ~halts (TM_from_str "1RB---_0LC1RG_0LC1LD_1RE0LD_0RF1RA_1RF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RC1RD_1LE0RD_0LF1LA_1LF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_0LC1LF_1RF1RG_1LC0RE_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_0RC1RF_1LF1LG_1RC0LE_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1LE_1LF1LA_1LA1LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1RE_1RF1RA_1RA1RE_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1LG1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1RG1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1LE0LD_1LA1LF_1LE1LA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1RE0RD_1RA1RF_1RE1RA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_09 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LG_0LE0RD_0LF1LF_1RB1LA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1446_10 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LE_1RE0RE_0LF0RG_0RC1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RE_1LE0LE_0RF0LG_0LC1RF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1446_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_1RF0LE_0LB0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_1LF0RE_0RB0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1446_12 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LF_1RE1RD_1LC0RG_0LF0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RF_1LE1LD_1RC0LG_0RF0RE_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1446_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RF_1RF1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1446_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_0LB---_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_15 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1RE1LC_0RF0RE_1LA0RB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_16 : ~halts (TM_from_str "1RB---_1LC0RA_0RG0RD_1LE1RD_0LF0LE_0LC1RB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG0LD_1RE1LD_0RF0RE_0RC1LB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1446_17 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LF1RF_0RG0LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RF1LF_0LG0RB_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_0LG1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_0RG1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1446_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_1RA1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_1LA1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1446_20 : ~halts (TM_from_str "1RB---_1LC0RE_0RF1LD_1LE1RG_1LF1RA_0RD0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LF1RD_1RE1LG_1RF1LA_0LD0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_21 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_0LE0RD_1LA1LC_1RD0RE_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC1RE_1LD0LC_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC1LE_1RD0RC_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1446_23 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RC_1LG0RF_1LD1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1446_24 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1LG_1LD1RF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1RG_1RD1LF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
