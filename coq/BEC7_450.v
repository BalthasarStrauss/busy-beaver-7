(* BEC7_450.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 450) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_450_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_0RE1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_450_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RF0LD_1LE0LA_0LF1LD_1RG1RF_0LG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_450_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RA0LB_1LE0RF_1LB1RF_0RE1RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LA0RB_1RE0LF_1RB1LF_0LE1LG_0LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_450_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LA1LD_0LB0LE_1RF1LE_0RG0RF_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_450_04 : ~halts (TM_from_str "1RB---_0LC1LE_1LA1LD_0LC0LG_1RF1LE_1RD0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_450_05 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0RD_1LE1RD_1LC0LE_0RD1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF0LD_1RE1LD_1RC0RE_0LD1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_450_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0LC_1LE1LC_0RF0LF_1LB1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_450_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_450_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_1RC0LF_1LE1LF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_450_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_1RB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_1LB1LG_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_450_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RF_0LD0LE_1RA1RC_0RC1RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LF_0RD0RE_1LA1LC_0LC1LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_450_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RD1RE_0RF1LE_0RG1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LD1LE_0LF1RE_0LG1RA_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_450_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1RD_0RG1LE_0RD1LF_0LE1LA_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1LD_0LG1RE_0LD1RF_0RE1RA_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_450_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LC_1LG1LE_1RF0LE_0RF1RD_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_450_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1RE0LD_0LB0LF_0RG1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1LE0RD_0RB0RF_0LG1LA_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_450_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RG0LF_0LE1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LG0RF_0RE1LA_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_450_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1RA_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1LA_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_450_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE0LE_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE0RE_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_450_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RB1RF_1RB1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LB1LF_1LB1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_450_19 : ~halts (TM_from_str "1RB---_1LC1LG_1LE1RD_0RD0RB_1LA0LF_0RE1LF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_450_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RG_0RF1RE_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LG_0LF1LE_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_450_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1LB0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1RB0LF_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_450_22 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE0LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE0RA_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_450_23 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_1LA1LE_1RG1LB_1LB0RF_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_450_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RA1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LA1LG_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
