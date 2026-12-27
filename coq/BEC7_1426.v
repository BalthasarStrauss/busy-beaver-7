(* BEC7_1426.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1426) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1426_00 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB1LG_0RF0RE_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1426_01 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LD1LC_0RE1LG_---1LA_1RB0RF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1426_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LD_1RE0RD_1LF1RD_1LG0LF_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_---1RD_1LE0LD_1RF1LD_1RG0RF_0LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1426_03 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LG_1RF0LE_0RF0RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1426_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RB1RA_---1LE_1LF0LA_1LC1LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1426_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RD_0RC1LE_1LF---_1LC1RG_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1426_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RB_0LE1LF_0RA1LE_0RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1LD0LB_0RE1RF_0LA1RE_0LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1426_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RG_1LF1RG_0LA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1426_08 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LB1RE_0LA1LD_---0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0RB1LE_0RA1RD_---0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB1RF_1LB0LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0RE_0LF1LC_1LF0RC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA0RE_0LF1LC_1LF0RC_1LB1RG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1426_12 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1LF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1426_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_0LA1LD_1LA0RF_1RE1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_0RA1RD_1RA0LF_1LE1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_1LE---_0LF1LA_1LG1LC_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1426_15 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LD0RC_1RE0LF_---1RC_0LG1LA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1426_16 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_1LA1LE_1RC1LG_1RB1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_17 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_1LA1RF_0LB0LG_1RD0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LC_1RA1LF_0RB0RG_1LD0LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1426_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LA_---0RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RA_---0LG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1426_19 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD1RC_---1RA_1RD1RF_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RD1LC_---1LA_1LD1LF_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1426_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1LA0RD_1LB0LF_---1LE_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1426_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LG0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1426_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1RC1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1426_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1RC1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1426_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
