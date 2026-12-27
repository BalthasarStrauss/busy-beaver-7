(* BEC7_979.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 979) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_979_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LB0LE_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_979_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LB_1RE1LG_1RF1LE_1RC0RF_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_979_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0RD_1RE0LD_0RB1RG_1LF0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RD0LD_1LE0RD_0LB1LG_1RF0RA_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_979_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_0LB0RD_1RF1LF_1LG1LA_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_979_04 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LB_1LA1LG_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_979_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_0LE0RE_0RG0LF_0LG1LF_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_979_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_1RD1LC_1RA0LC_1RC0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_1LD1RC_1LA0RC_1LC0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_979_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RB_0LD0LE_0LF0RG_1RG0RC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LB_0RD0RE_0RF0LG_1LG0LC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_979_08 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RB_1LE1RC_0RF0LE_0LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LB_1RE1LC_0LF0RE_0RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_979_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RE_1RE0LD_1LF0RE_1LB1LG_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_979_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LF_0LE0LD_0RA0LC_0RG1RB_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RF_0RE0RD_0LA0RC_0LG1LB_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_979_11 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1RB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1LB_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_979_12 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1LC_1RB0LC_0RG1RF_1RG1RB_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RD1RC_1LB0RC_0LG1LF_1LG1LB_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F C (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_979_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA1LE_1RF1LE_0RD0RF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_979_14 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1LD_1RC1RE_1LF1RE_0LG0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LB1RD_1LC1LE_1RF1LE_0RG0RF_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_979_15 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LC_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_979_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0RD_1LB1LE_1LD0LE_1RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA0LD_1RB1RE_1RD0RE_1LG1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_979_17 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1LG_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_979_18 : ~halts (TM_from_str "1RB---_1LC0RG_---1RD_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_---1LD_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_979_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_1LC1RF_0RA0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_0LA0LB_0RC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_979_20 : ~halts (TM_from_str "1RB---_1LC1LD_1LC1LA_1RE0LD_0RE1RF_1LG0RF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_979_21 : ~halts (TM_from_str "1RB---_1LC1LE_0RF0LD_1RD0LE_1LB0LF_0LA1RG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_979_22 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LB_1LE1RD_1RF0LD_0RF0LG_0RA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_979_23 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0LF_0RF0RB_1RF0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0RF_0LF0LB_1LF0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_979_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0LE_1RE0RF_1LD1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0RE_1LE0LF_1RD1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
