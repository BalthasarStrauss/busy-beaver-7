(* BEC7_1713.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1713) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE0RF_1RB1RA_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE0LF_1LB1LA_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1713_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LA_0LB1LB_1RF1LE_0RG0RF_1RB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1713_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_0RF1RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1713_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LF0LD_1RE1LB_1RB0LF_1LE1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1713_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LA0LE_1RF1LC_0RB0RG_1LF0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LA_1LE0LF_0RF0LD_1LG1RC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1713_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LC_1LE1RF_1RB0LE_1LB0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RC_1RE1LF_1LB0RE_1RB0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1LE0LF_0LC1LC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1713_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1LE1LF_0LC1RC_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1713_09 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1713_10 : ~halts (TM_from_str "1RB---_1LC0LE_1LG1LD_0RE0LG_1RD0RF_0RB1RF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RG1RD_0LE0RG_1LD0LF_0LB1LF_0RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1713_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0RD_0RC1RE_1RC0LG_0LA1LB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1713_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_0RB1RF_1LG0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_0LB1LF_1RG0LD_1LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1713_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_1LC1RF_0RB1RF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_1RC1LF_0LB1LF_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_14 : ~halts (TM_from_str "1RB---_1LC1LD_1LF0RB_1RE0LD_0RE0RB_1LA0LG_0RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_15 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_1RE1LD_0LF0RE_0RG0LA_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1713_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RA_1RE0RF_0LG1RF_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LA_1LE0LF_0RG1LF_0RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1713_17 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RF_1LC1RG_1RA0RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LF_1RC1LG_1LA0LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1713_18 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LC_1LE1LC_0RF1LA_0LB1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1713_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_0LG0RB_1LB0LG_0RC0RA_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1713_20 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RF1LE_0LE1LD_1RC0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1LF1RE_0RE1RD_1LC0LF_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1713_21 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LB_1RE0RF_1LF1RE_0LG0LF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RB_1LE0LF_1RF1LE_0RG0RF_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1713_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RE_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1713_23 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LG1RG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RG1LG_0LC0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1713_24 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0LA1LE_0LG1LD_1RB1LF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.
