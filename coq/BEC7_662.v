(* BEC7_662.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 662) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_662_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LA_0LB1LB_1RF1LE_0RG0RF_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_662_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LC1RD_1RE1LF_0RB0LA_0LD1LG_0LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_662_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF1LA_0RA0RF_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_662_03 : ~halts (TM_from_str "1RB---_0LC1LG_0LD1LC_1RE1LB_1RF0LA_1LC0RF_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_662_04 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0RD_1LE1RD_1LC0LE_0LG1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF0LD_1RE1LD_1RC0RE_0RG1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_662_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RB1LD_1LC0LG_0RE0RF_1RB0RA_0RB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_662_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_0LE1LG_1RA1LF_0LC0LD_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_662_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RC_0LD0LE_1RA1RF_0RG1RE_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LC_0RD0RE_1LA1LF_0LG1LE_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_662_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_1LB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_1RB1LG_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_662_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RF0LE_0LB1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LF0RE_0RB1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_662_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_1LB0LD_1RF1LE_0LG0RF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_662_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LC_0LE0RD_0RC1LF_0LB0LA_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_662_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG0LA_0RF0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_662_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LC_1RA0LC_1RG0RF_1RE1RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RC_1LA0RC_1LG0LF_1LE1LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_662_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RF_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LF_1RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_662_15 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0LD_1RE1LD_0LF0RE_0RD1LG_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_662_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1LC_1RE0LG_0RE0RF_1RA0RC_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_662_17 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_662_18 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_0RE0LD_1RF0RG_0LG0RA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_0LE0RD_1LF0LG_0RG0LA_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_662_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LE0LD_1RE0RF_1LD1RB_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RE0RD_1LE0LF_1RD1LB_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_662_20 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LB_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_662_21 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RE1LE_1RB0LF_0LG0LB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_662_22 : ~halts (TM_from_str "1RB---_1RC1LD_0LD0LC_1RF0RE_1LC1RE_0RG1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RD0RC_1LF0LE_1RC1LE_0LG1LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_662_23 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_0RG1RE_0LF0LE_0RA1LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LD_0LG1LE_0RF0RE_0LA1RE_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_662_24 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RC_0LE0LF_1LF0LD_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
