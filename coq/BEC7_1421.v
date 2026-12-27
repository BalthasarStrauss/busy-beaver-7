(* BEC7_1421.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1421) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA0LB_1LF0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA0RB_1RF0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1421_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1RB0LA_0RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1LB0RA_0LG0RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_02 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA0RG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RA0LD_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LA0RD_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1421_04 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1RA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1421_05 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1LA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1RA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1421_06 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD---_1LE1RD_1LF0LE_0RB0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD---_1RE1LD_1RF0RE_0LB0LG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1421_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_0LF1RF_0RG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_0RF1LF_0LG0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_0LD0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_0RD0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RE_1LB1RD_1RF1LE_---0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LE_1RB1LD_1LF1RE_---0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1421_11 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RA_1RE0LB_1LB0RD_0LB1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1LA_1LE0RB_1RB0LD_0RB1RE_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1421_12 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0LF0LE_0RG0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0RF0RE_0LG0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1421_13 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RC_0LD1LE_1LA1LF_0RB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LC_0RD1RE_1RA1RF_0LB0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1421_14 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0LD_0LC0RF_1LB0RD_1RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LE0RD_0RC0LF_1RB0LD_1LE---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1421_15 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1RF0RB_0LA0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1LF0LB_0RA0LC_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1421_16 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1421_17 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LC1LD_0LE1LA_0LF---_1RB1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1421_18 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0RA_1LA0LE_1LF1LD_0LB0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
