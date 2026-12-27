(* BEC7_134.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 134) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_134_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE0RA_---1RF_1RG1LB_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_0LE0LA_---1LF_1LG1RB_0LC0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_134_01 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_0LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_0RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_134_02 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA1LB_0RD1RC_---0RF_1RA0LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_134_03 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE0RA_1LF1RE_0RG0LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE0LA_1RF1LE_0LG0RF_0RC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_134_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_---0LF_1LG1LD_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_134_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_0RG0LF_---1LG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_134_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_1RB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_134_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LB0LD_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_134_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE0LF_1LA1LG_1LE1LD_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_134_09 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LC1LA_---0RE_1LF1RE_0RG0LC_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RC1RA_---0LE_1RF1LE_0LG0RC_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_134_10 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0RE_0RC1RE_1RA0LF_---1LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0LE_0LC1LE_1LA0RF_---1RG_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_134_11 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_---1RG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_---1LG_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_134_12 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_1LE0RD_0LE1LF_1RE1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_1RE0LD_0RE1RF_1LE1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_134_13 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RG_0LB1RF_1RA---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LG_0RB1LF_1LA---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_134_14 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RD0LB_1LA1RG_1RF1RE_1LC0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LD0RB_1RA1LG_1LF1LE_1RC0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_134_15 : ~halts (TM_from_str "1RB1RE_0LC1RE_1LD1RC_0RB0LD_1LA0RF_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LE_1RD1LC_0LB0RD_1RA0LF_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_134_16 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LF_0LE1LA_1RC1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_134_17 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LA0RD_1RC---_1LF1RE_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RC_1RA0LD_1LC---_1RF1LE_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_134_18 : ~halts (TM_from_str "1RB1RE_0RC0LG_0LD0RA_0RE1RD_1LF0RD_1LG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_0RD0LA_0LE1LD_1RF0LD_1RG---_1RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_134_19 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_1LE1RC_1RB0LF_1LD0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1LD0RG_1RE1LC_1LB0RF_1RD0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_134_20 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_1LE0RA_1LA0LF_0LE0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD---_1RE0LA_1RA0RF_0RE0RG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_134_21 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RA_1LA0LD_0RG1LF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LE_1RD1LA_1RA0RD_0LG1RF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_134_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF1RF_1RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF1LF_1LA0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_134_23 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_0LC1LB_0RB1LF_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0LE0RD_0RC1RB_0LB1RF_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_134_24 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LE0LD_1LB0LE_1RA1RF_0LG0RE_---1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.
