(* BEC7_742.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 742) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_742_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LE1RF_1LG1LA_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_742_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RF_1LA0RG_0LA0RD_---1RE_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD1LF_1RA0LG_0RA0LD_---1LE_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0011 *)
Lemma bec7_742_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RG_---1RE_0LA1RF_1LA0RC_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LG_---1LE_0RA1LF_1RA0LC_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_742_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF1LD_1RA0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF1RD_1LA0RE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_742_04 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LC_0RE0RD_0RF1RE_0LG1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_742_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_742_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD---_1LE1RC_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD---_1RE1LC_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_742_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LD0RD_1LE0LC_1LA---_0RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RD0LD_1RE0RC_1RA---_0LG0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D A [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_742_08 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LD1LB_1RE---_0LA1RG_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_742_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_0RE1RB_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_0LE1LB_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_742_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LB_1LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_742_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_1RE0RC_1RF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD---_1LE0LC_1LF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_742_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_742_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1LA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_742_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1RC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_742_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LG0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_742_16 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_0LE1RG_1LA---_0RE1LE_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_742_17 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_0LE---_1LA0RB_0LA1LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LB_0RE---_1RA0LB_0RA1RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A F [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_742_18 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RC0RE_1LF1RF_0RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LC0LE_1RF1LF_0LC0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_742_19 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_0LE1LD_1RA0LF_1LC1LC_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_742_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF0RD_1RC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_742_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RD1LA_1RE0RD_1LF1RD_---0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LD1RA_1LE0LD_1RF1LD_---0RG_1RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_742_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0RB1LA_0LF---_1RB0LC_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_742_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1LE0LC_1LF---_1LG1RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1RE0RC_1RF---_1RG1LG_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_742_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_0RA0RF_0RA1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_0LA0LF_0LA1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
