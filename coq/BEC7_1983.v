(* BEC7_1983.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1983) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1983_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_0LE0RA_0RA0LD_0RC1RG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_0RE0LA_0LA0RD_0LC1LG_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1983_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RC1RD_0RE0RF_1LA1RG_1LB0RF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LC1LD_0LE0LF_1RA1LG_1RB0LF_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1983_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_1RE1LG_0LG1RB_1RB0RB_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1983_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0RB_1LE0RD_0LE1LF_1RF1RG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LD0LB_1RE0LD_0RE1RF_1LF1LG_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1983_04 : ~halts (TM_from_str "1RB---_0LC1RC_0RA1RD_0RE1LD_1RF0LG_1RG0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LA1LD_0LE1RD_1LF0RG_1LG0LG_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1983_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RD1RC_0LE0RB_1LF1LE_1RB0LD_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1983_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_0LB0RD_1RF1LG_1LF0LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_1LE0LD_1RF0LE_0RG1RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_1RE0RD_1LF0RE_0LG1LA_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1LE_1LF1LA_1RD1LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1RE_1RF1RA_1LD1RE_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1983_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LD1LE_1LF0RG_1LA1LE_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RD1RE_1RF0LG_1RA1RE_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1983_11 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RB_0LB1RC_1LF1RA_1LG0LF_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LB_0RB1LC_1RF1LA_1RG0RF_0LE0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1983_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0LC0RE_1RF0RE_1RC1RA_1RE0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LE0LD_1RE0RF_1LD1RB_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RE0RD_1LE0LF_1RD1LB_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1983_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LC1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_15 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RG0RF_1RF0RA_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LG0LF_1LF0LA_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1983_16 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1RD1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1983_17 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0LB0LE_1LA0RF_1LB1LF_0RC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1983_18 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_1LF1LC_1RD0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1983_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA1LG_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1983_20 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RG1LE_1LA0LF_1LB0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1983_21 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_0LG1LF_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1983_22 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1LG_1LD0LE_1LA0LF_0RF0RC_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1983_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE1LB_1RF1LD_0LG0LF_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1983_24 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG0LE_0LD0LF_0RC0RA_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RG0RE_0RD0RF_0LC0LA_1LG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.
