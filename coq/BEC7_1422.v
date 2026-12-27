(* BEC7_1422.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1422) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1422_00 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1LD_0LB---_1RF1LE_0RA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1422_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LC1LD_1LE1LA_0RG1RF_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1422_02 : ~halts (TM_from_str "1RB---_0LC1LD_0LG1LA_1LC0LE_1RF1LE_0RD0RF_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1422_03 : ~halts (TM_from_str "1RB---_0LC1LD_0LG1LA_1LC1LE_1RF0LE_0RF0RD_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1422_04 : ~halts (TM_from_str "1RB---_0LC1LG_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1422_05 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RG_1LE1RG_1LF0LE_1RC1LA_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1LD0LG_1RE1LG_1RF0RE_1LC1RA_1LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1422_06 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LB_1LA1LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1422_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RC_0LE1LE_1LE1LA_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1422_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LE0LD_1RA1LC_1LD1RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RE0RD_1LA1RC_1RD1LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1422_09 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RC_1RE0RF_1LD0LB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LC_1LE0LF_1RD0RB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1422_10 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RF_1LE0RB_0LE1RF_1LG0LB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LF_1RE0LB_0RE1LF_1RG0RB_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1422_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_1LE0LA_1LE0LF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0100 *)
Lemma bec7_1422_12 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RE_1LE0RA_0RA0LF_0LG0LB_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LE_1RE0LA_0LA0RF_0RG0RB_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1;0;0] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1422_13 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RA_1LE0RD_0LE1LF_1RB0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LA_1RE0LD_0RE1RF_1LB0LG_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1422_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_1RE0RE_1LB0RD_0LG0LC_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1422_15 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LC_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_1422_16 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1RB_0RB1LA_0LE0LF_1RG1RD_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE1LB_0LB1RA_0RE0RF_1LG1LD_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1422_17 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LC_1LG0LE_1RF1LE_1RD0RF_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1422_18 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_1LB1RB_1RG0RF_1RA1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD0RC_1RB1LB_1LG0LF_1LA1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1422_19 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1LD_1RE1LG_0RA1RB_0RB1RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC1RD_1LE1RG_0LA1LB_0LB1LE_0RE1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1422_20 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1RE0LD_0LB1RB_0RG1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1LE0RD_0RB1LB_0LG1LA_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1422_21 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1RE0LD_0LB1RG_0RG1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1LE0RD_0RB1LG_0LG1LA_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1422_22 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1RC_1LE0RE_1LF0LG_1RC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD1LC_1RE0LE_1RF0RG_1LC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1422_23 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC1LB_0RB1RF_0LG1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC1RB_0LB1LF_0RG1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1422_24 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC1LB_0RB1RF_1RB1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC1RB_0LB1LF_1LB1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.
