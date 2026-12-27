(* BEC7_944.v — 18 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 944) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_944_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_1LE1RD_1LC0LE_0RG1LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_1RE1LD_1RC0RE_0LG1RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_944_01 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA1RD_1LE1RD_1LC0LE_0RA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA1LD_1RE1LD_1RC0RE_0LA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_944_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RB0RB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LB0LB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_944_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD1LB_0LE---_1RA0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_944_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RC_0LD1LE_1RA1RC_0RG1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_944_05 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LD_1LE1RA_0LE0LA_1LE0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RD_1RE1LA_0RE0RA_1RE0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_944_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LE_0RE0LD_1LC1RA_0RB---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RE_0LE0RD_1RC1LA_0LB---_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_944_07 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0RG_0RC0LF_0LE1RB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0LG_0LC0RF_0RE1LB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_944_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RD_1LB1LE_0RF1RE_0LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LD_1RB1RE_0LF1LE_0RB0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_944_09 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD---_1LE1RD_0LF0LE_1LG0RD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0LD---_1RE1LD_0RF0RE_1RG0LD_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_944_10 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_0LF1RF_0RB0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_0RF1LF_0LB0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_944_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0LA_0RB1RF_0LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0RA_0LB1LF_0RA0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_944_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RD1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_944_13 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1RB_0RF1RA_1LD1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1LB_0LF1LA_1RD1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_944_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE0RD_---0RE_1RF0LE_0RB1RF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE0LD_---0LE_1LF0RE_0LB1LF_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_944_15 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RC_1LE1RA_0LF0LD_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_944_16 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LA1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_944_17 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD---_0RE0LD_1LF1RB_1LD1RF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD---_0LE0RD_1RF1LB_1RD1LF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
