(* BEC7_407.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 407) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_407_00 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RE_0LC---_1LA1RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LE_0RC---_1RA1LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_407_01 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_0LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_407_02 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RC_0RF1RE_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LC_0LF1LE_1RD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_407_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_1RE0LG_1LB0RD_0LB1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_1LE0RG_1RB0LD_0RB1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_407_04 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LB_0RF0LE_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1RB_0LF0RE_1RD1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_407_05 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_0RF0LE_0LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_0LF0RE_0RA---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_407_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1LA_0RE---_1LF1RE_1RE1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC1RA_0LE---_1RF1LE_1LE1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_407_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD---_0LD1LA_0RF1RG_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD---_0RD1RA_0LF1LG_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_407_08 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LG1RD_1RC1LE_0RA0RF_---0RD_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RG1LD_1LC1RE_0LA0LF_---0LD_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_407_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_1RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_407_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1LG0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_407_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RC_0RE0LD_1LC1RF_1RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LC_0LE0RD_1RC1LF_1LA0LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_407_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1RC1LB_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1LC1RB_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_407_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LG_1RF---_0RB1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RG_1LF---_0LB1LF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_407_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0RA_1RF---_1RD0LD_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0LA_1LF---_1LD0RD_1RF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_407_15 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE0RG_0RF0RD_1LC---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE0LG_0LF0LD_1RC---_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_407_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LF_1RF0RG_0RA---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RF_1LF0LG_0LA---_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_407_17 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RG_1RA1RF_0RD---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LG_1LA1LF_0LD---_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_407_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA1RG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA1LG_1RC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_407_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RB0LD_1LE0LD_1LB0RC_1RA0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LB0RD_1RE0RD_1RB0LC_1LA0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_407_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE0LE_0RF1RB_1RB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1RE0RE_0LF1LB_1LB0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_407_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_0LD0LE_1LG0LF_1LE---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_0RD0RE_1RG0RF_1RE---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_407_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LA0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_407_23 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_407_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_0RF0LE_1LC0LE_1LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_0LF0RE_1RC0RE_1RD0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
