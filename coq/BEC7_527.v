(* BEC7_527.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 527) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_527_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF0RC_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_527_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LG0LE_1LF0RB_0LD---_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_527_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LC_1LD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_527_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LF0LC_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0LA_1RE1RD_0RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0RA_1LE1LD_0LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LC1RD_---1RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RC1LD_---1LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_06 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_1LE0RD_0LE0LA_1RG1RF_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_1RE0LD_0RE0RA_1LG1LF_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_527_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LG_1RD---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_08 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD0RG_0RE0RC_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD0LG_0LE0LC_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_527_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_0RB0LA_1LE0LF_1RG1LF_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD1LA_1RC0RF_1LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD1RA_1LC0LF_1RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_527_11 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LF1LD_1RE0LD_0RE0RB_---1LG_0LB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_527_12 : ~halts (TM_from_str "1RB1LC_0LA0RA_0LD0LE_0LE0LG_1RF1LE_0RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_527_13 : ~halts (TM_from_str "1RB1LC_0LA0RB_1RD1LE_---0RE_1LA0LF_1LG1RD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_527_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD1LC_0LB0RD_0LF0LA_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_527_15 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB1RD_1RB0LE_0RF0RE_1RG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB1LD_1LB0RE_0LF0LE_1LG1LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_527_16 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LC_0RD1RA_1RG0RF_0RE---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RC_0LD1LA_1LG0LF_0LE---_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_527_17 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1LC_0LE0RD_0RB1LE_1LG0LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_527_18 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC0RA_0RF0LA_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC0LA_0LF0RA_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_527_19 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_0LF1RB_1RC1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_527_20 : ~halts (TM_from_str "1RB1LC_1LC1RB_---0LD_1LA0RE_1RF0RE_1LG1RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_---0RD_1RA0LE_1LF0LE_1RG1LE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_527_21 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RA_1LE1RD_0RF0LE_0LD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LA_1RE1LD_0LF0RE_0RD1RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_527_22 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LF0LD_1LA0LC_1LD0RB_1RD1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_527_23 : ~halts (TM_from_str "1RB1LD_0LC1LE_0RF0LD_1LA0LG_1LB1RF_1RE0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_527_24 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_1RF1RD_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_1LF1LD_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
