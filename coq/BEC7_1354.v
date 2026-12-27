(* BEC7_1354.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1354) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1354_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1354_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LD0RC_1LE0LD_0RF0RD_0RB1RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RD0LC_1RE0RD_0LF0LD_0LB1LG_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1354_02 : ~halts (TM_from_str "1RB---_0LC0RB_1LF0LD_1LE1LD_1RF0LC_0LC1RG_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1354_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RA1LD_0LC0RE_0RF1RF_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LA1RD_0RC0LE_0LF1LF_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1354_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_1RB1LF_1RB0RE_1LG0LF_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1354_05 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1LC_0LE0LD_1LF1LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1354_06 : ~halts (TM_from_str "1RB---_0RC---_1LD1RC_0RE0LG_1LF1RE_0LG0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD1LC_0LE0RG_1RF1LE_0RG0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1354_07 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_0RE1LF_1RC1RE_1LD0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_0LE1RF_1LC1LE_1RD0RF_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1354_08 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_0RE0RD_1LA1LG_0LB1LG_1LF0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1354_09 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LE_1LC1LF_1RA0LG_1RB1LF_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1354_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LG0LF_0LD1LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1354_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LF_1LE1RD_0RC0LE_0RA1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RF_1RE1LD_0LC0RE_0LA1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1354_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0LD_1RE0RF_1RC1LA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_0RE0RD_1LE0LF_1LC1RA_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1354_13 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_0LE0LD_1RA1LC_1RE1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_0RE0RD_1LA1RC_1LE1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1354_14 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1LC_1LE0LF_0LC1LA_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1354_15 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RC_1LE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1354_16 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1LC_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1RC_1RF0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1354_17 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LC_0RG0RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RC_0LG0LD_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1354_18 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LB_1RA0LF_0LE0LB_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RB_1LA0RF_0RE0RB_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1354_19 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_1RE0LA_1RF1LE_1RG0RF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1354_20 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1LD_0LE0RB_1RF0LE_0RF0RC_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1354_21 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1354_22 : ~halts (TM_from_str "1RB---_1LC0RC_1RA0RD_0RG1LE_1RF0LE_1RG1RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LA0LD_0LG1RE_1LF0RE_1LG1LF_1RD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1354_23 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1RC_1LE0RE_1LF0LE_0RG0LF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1LC_1RE0LE_1RF0RE_0LG0RF_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1354_24 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1RG_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1LG_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
