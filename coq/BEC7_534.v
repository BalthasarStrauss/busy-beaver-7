(* BEC7_534.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 534) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_534_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_0RF1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_534_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1LE0LF_1RC0LG_1LG0LA_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_534_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0RB0LF_1RB1LG_1LA1RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_534_03 : ~halts (TM_from_str "1RB---_0LC1LE_1LA1LD_0LC0LB_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_534_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LE0LF_0LA1RF_0LG1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_534_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RA_1LE1RG_1LF0LE_0RC0RB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD1LA_1RE1LG_1RF0RE_0LC0LB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_534_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_1RG0LC_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_1LG0RC_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_534_08 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RE_1LE0LB_0RA0LF_0LG0LB_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LE_1RE0RB_0LA0RF_0RG0RB_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_534_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF0LG_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_534_10 : ~halts (TM_from_str "1RB---_1LC0RA_0RF0RD_0RB1LE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF0LD_0LB1RE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_534_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE0LA_1LF1RG_1RB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE0RA_1RF1LG_1LB0LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE0LG_1LF0RF_1RA1RF_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE0RG_1RF0LF_1LA1LF_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_0RF0RG_1RF1RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_0LF0LG_1LF1LA_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RB0RF_0LG1RF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LB0LF_0RG1LF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_1LG1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_1RG1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF1RF_0RG1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF1LF_0LG1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_0RD1LA_1LF1RB_1LE0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LG0LD_1RE1LD_0RF0RE_1LF1LA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_534_19 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE1LE_1RF1LB_1RA1RF_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE1RE_1LF1RB_1LA1LF_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_534_20 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LD_1RE0LA_1LB0LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_534_21 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LC_1RE0LC_0LG0RF_0RE1RA_1RD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_22 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_0RD0RB_1LA0LG_1RD0LF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_534_23 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD0RE_1LG0RF_1LC0RF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD0LE_1RG0LF_1RC0LF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_534_24 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1LE1LC_1RE0RF_1RB1RG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1RE1RC_1LE0LF_1LB1LG_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
