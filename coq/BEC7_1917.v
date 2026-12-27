(* BEC7_1917.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1917) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_00 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0LC_0LE0RG_1RA1LF_1LC0RD_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LD0RC_0RE0LG_1LA1RF_1RC0LD_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1917_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RD0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1917_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RG1RF_0RE0LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LG1LF_0LE0RG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1917_03 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RG1LE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LG1RE_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1917_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LC1LD_1RD1RE_1LB1LF_1LC0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RC1RD_1LD1LE_1RB1RF_1RC0LF_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1917_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_1LE1RD_1RF0LE_0LG1RF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_1RE1LD_1LF0RE_0RG1LF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1917_06 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_0RE0LE_1LA1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RE1RD_1LB0RD_0LB1LE_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LE1LD_1RB0LD_0RB1RE_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1917_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1LF1LE_0LC1LA_1RB1LF_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1917_09 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1RF0LE_0LG0LF_1RE1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1917_10 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1LC_0LF1LE_0LA1LF_1RG0LD_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1917_11 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RB_1LE0LD_1RB1LF_0LG0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LB_1RE0RD_1LB1RF_0RG0RE_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1917_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_1LE0LD_1RB0RG_1RE0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_1RE0RD_1LB0LG_1LE0RB_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_0LG1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_0RG1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1917_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LE_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RE_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LE_0RF0LD_1RD1RA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RE_0LF0RD_1LD1LA_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1917_16 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1917_17 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0RE0LD_0LF1RF_0RG1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0LE0RD_0RF1LF_0LG1LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1917_18 : ~halts (TM_from_str "1RB---_1RC1RB_0RD1RF_1LE0RC_0LE1RF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_0LD1LF_1RE0LC_0RE1LF_1RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1917_19 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LB0LE_1LA0LF_0LD1LC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1RB0RE_1RA0RF_0RD1RC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1917_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_0RA1RE_0LF0LE_0RG1LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_0LA1LE_0RF0RE_0LG1RE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_21 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RE1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LE1RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1917_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0LA1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0RA1LD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1917_23 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1LG_1RF1RB_0RG0RF_0LA0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F G [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1917_24 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD0RC_1LA1RD_---1RF_1RG0RF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD0LC_1RA1LD_---1LF_1LG0LF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
