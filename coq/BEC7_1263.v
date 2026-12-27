(* BEC7_1263.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1263) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_0RE0RD_1LF1RE_1LG0LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1263_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1LE0RG_1RB0LF_0LE1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1RE0LG_1LB0RF_0RE1RD_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1263_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1RE_0RF1RE_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1LE_0LF1LE_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1263_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LF_0LB0RG_1LF0LA_1LC0LD_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1263_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1LE1RD_0LF0LE_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LE_1RE1LD_0RF0RE_0LA0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1263_05 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LF_0LE0RD_0LG1LA_1LC0LF_1RB1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1263_06 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LE_1RE0RC_0LF0RG_0RC1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RE_1LE0LC_0RF0LG_0LC1RF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1263_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_0RF0LE_0LG1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_0LF0RE_0RG1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1263_08 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RF_0LE0LD_1RA1LC_0RG1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LF_0RE0RD_1LA1RC_0LG1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_09 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LA_0LE1LD_1RF1LE_0RG0RF_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_10 : ~halts (TM_from_str "1RB---_1LC0RG_---1RD_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_---1LD_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1263_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE0RC_1RF1LB_1RA1RF_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE0LC_1LF1RB_1LA1LF_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1263_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LC1LB_0LF1RF_1RG1RA_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0RC1RB_0RF1LF_1LG1LA_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_13 : ~halts (TM_from_str "1RB---_1LC1LB_0LG0LD_0RD0RE_1LF1RE_1LA0LB_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1263_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RA_1RD0RF_0LG1RF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LA_1LD0LF_0RG1LF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_15 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RE0RE_1LF0RE_0LF1LG_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LE0LE_1RF0LE_0RF1RG_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1263_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF0RG_1LD1RF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD1LF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_1RG0RF_1RF0RA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_1LG0LF_1LF0LA_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_1263_20 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1LC_1RB0LC_1RA0RF_0RE1RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1RC_1LB0RC_1LA0LF_0LE1LG_1RG1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1263_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LD_1LA1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1263_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_0RA1LB_0LB0RD_1RG0RF_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LF_0LA1RB_0RB0LD_1LG0LF_1RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1263_23 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_0RE0LD_1RF1RA_0LB0RA_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_0LE0RD_1LF1LA_0RB0LA_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1263_24 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_1LE0LD_0RF1LD_1RA1RG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_1RE0RD_0LF1RD_1LA1LG_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
