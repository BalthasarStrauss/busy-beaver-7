(* BEC7_865.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 865) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_0RE1RA_1LF0RD_1LA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_865_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_1RE1LC_1RF0RB_1RA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RC_1LE1RC_1LF0LB_1LA0LG_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_865_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RC_1RB0LD_0RF1RG_---0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LC_1LB0RD_0LF1LG_---0LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_865_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LA_1RE1LC_0RF0RE_1RA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_865_04 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RD0LB_1LF1RE_1RD0RE_---0LA_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_05 : ~halts (TM_from_str "1RB0LC_1RC---_0LA0RD_1LE0RF_1LC1RF_0RE1RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RA0LD_1RE0LF_1RC1LF_0LE1LG_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_865_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RA_1RG1LE_0LE1LF_0RC0LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD1LA_1LG1RE_0RE1RF_0LC0RC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_865_07 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LE1RD_1LF0LE_0RC0RA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RE1LD_1RF0RE_0LC0LA_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_865_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD0RG_1LE0RD_0LE1LF_1RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD0LG_1RE0LD_0RE1RF_1LB0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_1LE0LA_0RB0LA_1LE1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_1RE0RA_0LB0RA_1RE1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_865_10 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RB1RA_1LA1LE_1LA1LF_0LG---_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D C B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_865_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1RC_1LE1RA_1LF0RB_1RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD1LC_1RE1LA_1RF0LB_1LG0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_865_12 : ~halts (TM_from_str "1RB0LD_1LC1LD_---1LA_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_865_13 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LF1LE_---0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_865_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_865_15 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RF0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_0RA1RD_1LF0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_16 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0RC_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LF1LC_0LA1LF_1RG1RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RF1RC_0RA1RF_1LG1LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_865_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA0RF_1RC---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA0LF_1LC---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_865_19 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD---_1LE1LD_0LF1LC_1LA0LC_0RB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_865_20 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_0RA1RE_1LF0LG_1LA0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_865_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_1LG1RE_0RF---_1RD1LD_1LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_865_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA---_1RG1RE_1LF0RE_0LF1LD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA---_1LG1LE_1RF0LE_0RF1RD_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_865_23 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0RB1LA_1RF0LG_1LB0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_865_24 : ~halts (TM_from_str "1RB0LE_0LC1RD_---0LD_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
