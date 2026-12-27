(* BEC7_978.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 978) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_978_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_1RD0RE_1LC1LA_---0RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_1LD0LE_1RC1RA_---0LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_978_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0LF_1RC1LE_1LD0LE_0LG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0RF_1LC1RE_1RD0RE_0RG0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_978_02 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_0RB1LE_0LF0LE_0RG1RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_0LB1RE_0RF0RE_0LG1LC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_978_03 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA0RE_1LF1RE_1LD0LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA0LE_1RF1LE_1RD0RF_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_978_04 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1RE0RD_0RF1RC_1RG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LG0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_978_05 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RG1RD_0RE1RC_1LF0RA_1LB1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LG1LD_0LE1LC_1RF0LA_1RB1LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_978_06 : ~halts (TM_from_str "1RB1RG_0RC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_978_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RC_0RE0LD_1LA1RF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LC_0LE0RD_1RA1LF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_978_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RD_---0RF_1RD0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LD_---0LF_1LD0LA_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_978_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE0LF_1RF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE0RF_1LF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_978_10 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD0RG_0LD1LA_0RF---_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD0LG_0RD1RA_0LF---_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1111 *)
Lemma bec7_978_11 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD---_1LE0LD_1RB1LD_0RF0RA_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD---_1RE0RD_1LB1RD_0LF0LA_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_978_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD1RC_1LE---_1RC1LF_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD1LC_1RE---_1LC1RF_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_978_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RF0LD_1RE0LC_0LB0RG_1RD1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LF0RD_1LE0RC_0RB0LG_1LD1RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_978_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_978_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_978_16 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0RB_1LE1RD_0RF0LE_0LD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0LB_1RE1LD_0LF0RE_0RD1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_978_17 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1RG1LE_1RC0LE_---1RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1LG1RE_1LC0RE_---1LA_1RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_978_18 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RG_1RF0LE_0LD1LC_---1LA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LG_1LF0RE_0RD1RC_---1RA_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
