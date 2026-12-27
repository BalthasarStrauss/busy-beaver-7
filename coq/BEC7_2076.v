(* BEC7_2076.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2076) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2076_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1RD_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1LD_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_01 : ~halts (TM_from_str "1RB---_0LC0LF_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2076_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LA0LE_1RF1LC_0LC0RG_1LF0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_03 : ~halts (TM_from_str "1RB---_0LC1RA_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2076_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LE1RC_0RG0LF_1LE0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LE_1RE1LC_0LG0RF_1RE0RF_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2076_05 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LD_1LA1LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2076_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RA_1RE1RF_1LF1RE_0LG0LF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LA_1LE1LF_1RF1LE_0RG0RF_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2076_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RA_1LE1RD_0LF0LE_0RA0LG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LA_1RE1LD_0RF0RE_0LA0RG_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1LE_1LF1LA_1RF1LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1RE_1RF1RA_1LF1RE_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2076_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1RE_1LF1LA_1LA1LE_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1LE_1RF1RA_1RA1RE_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1LE0LD_1LA1LF_1LE1LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1RE0RD_1RA1RF_1RE1RA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_11 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LE_1LE0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RE_1RE0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2076_12 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE1LB_1RB0LE_1RB0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE1RB_1LB0RE_1LB0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2076_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_0LE1RC_1LF1RE_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_0RE1LC_1RF1LE_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2076_14 : ~halts (TM_from_str "1RB---_1LC0LC_0LA0LD_1RE1LC_1RF1LB_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2076_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_1LE0LD_0RF0RG_1RB1RE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_1RE0RD_0LF0LG_1LB1LE_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2076_16 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1LE0RD_1RE1RF_1RD1RA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2076_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RC0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LA1RE_1LE1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2076_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB1LB_0RG1RF_0LF1RB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RB1RB_0LG1LF_0RF1LB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2076_20 : ~halts (TM_from_str "1RB---_1LC0RF_1LC0LD_1RE1LD_1RF0RE_0LG0RB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_2076_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LE_1RF1LG_0RG0RB_0LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2076_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_1RB1RF_1LF1RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_1LB1LF_1RF1LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2076_23 : ~halts (TM_from_str "1RB---_1LC1LE_0RF1LD_1LA1RB_1LB0LE_0LD1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2076_24 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0LE0LD_0RF1RB_1RG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0RE0RD_0LF1LB_1LG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
