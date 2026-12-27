(* BEC7_232.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 232) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_232_00 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RC1RA_0LF0RE_0LG0LE_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RE1LD_0LC1LA_0RF0LE_0RG0RE_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_232_01 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RG_1LE0LD_0RF0LA_---0RC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LG_1RE0RD_0LF0RA_---0LC_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_232_02 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE0RG_0LC1RE_1LB0RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE0LG_0RC1LE_1RB0LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_232_03 : ~halts (TM_from_str "1RB1RD_0RC0RE_1RD1LC_0LE0RD_0LA1LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_232_04 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0RA_1LE0RD_0LF1LE_0RB0LG_0LB1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_232_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_0LE1RF_1LC0RG_0RE1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_0RE1LF_1RC0LG_0LE1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_232_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RG_1LB1LE_1LB1LF_---1LC_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_232_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RC_0RE0LE_1LF1RC_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_232_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF0RB_1LC1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF0LB_1RC1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_232_09 : ~halts (TM_from_str "1RB1RE_0LC1LA_1LD1LC_1RA1RF_0LD0RE_---0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_232_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA1LD_0RA1RF_0LE0RC_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LA1RD_0LA1LF_0RE0LC_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_232_11 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_0RF0RG_0RG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_0LF0LG_0LG---_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_232_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_0LC1LB_0LF0RF_1LG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_0RC1RB_0RF0LF_1RG1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_232_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD1LB_0LE0RD_1RA1LF_0LG0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_232_14 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_1LE1RF_---0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_1RE1LF_---0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_232_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RG_0LE0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LG_0RE0LF_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_232_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RD1RB_0LE0LF_---1LG_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_232_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA1LF_1LD0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA1RF_1RD0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_232_18 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LB_1LE0RA_1LC0RG_0RE---_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LD0RB_1RE0LA_1RC0LG_0LE---_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_232_19 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RB_1LE1RD_0RC0LE_1RG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_232_20 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_232_21 : ~halts (TM_from_str "1RB1RF_1LC---_0LG1LD_0RE1RD_0RF1RA_1LG0RE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RG1RD_0LE1LD_0LF1LA_1RG0LE_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_232_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RG0RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_232_23 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE1RD_0RG1RC_0LE1LA_1LE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE1LD_0LG1LC_0RE1RA_1RE0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_232_24 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RB_1RA0LE_0LD1LC_---0RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0LB_1LA0RE_0RD1RC_---0LG_0LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
