(* BEC7_333.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 333) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_333_00 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD1RB_1RF1RE_1LA0RD_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD1LB_1LF1LE_1RA0LD_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_333_01 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RE1LD_1LB0LF_1RB1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_333_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_1LE0RD_0LA0LF_1LG1RA_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_333_03 : ~halts (TM_from_str "1RB1LE_1LC0LB_0RA1RD_1LB1RD_0RF---_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RB_0LA1LD_1RB1LD_0LF---_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_333_04 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RA1LD_1LC0LG_---1RF_1RC0RF_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_333_05 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD1LB_1LA0RD_1LF1RE_---0LG_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_333_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF1LA_1LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_333_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---0RA_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_333_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RE1LD_1LA0LF_0RG1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_333_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF0LG_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_333_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_333_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_333_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1LB_0LG0LF_1RC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_333_13 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_333_14 : ~halts (TM_from_str "1RB1LF_0LC0RA_1LE1RD_1RC---_1LF0LF_0RG0LE_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_1RE1LD_1LC---_1RF0RF_0LG0RE_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_333_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_333_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD0LF_1RE0RG_1RF---_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_333_17 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1LD_1RE1LG_0LC0RE_0LB0LF_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_333_18 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE1RD_1LA0RG_1LA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE1LD_1RA0LG_1RA0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_333_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RB1RF_0RG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LB1LF_0LG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_333_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_1LE1LB_1RA0RG_0RC0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_1RE1RB_1LA0LG_0LC0LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_333_21 : ~halts (TM_from_str "1RB1LF_1RC0LF_0LD0RG_0LF0LE_---1LA_1LB0RC_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_333_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_1RF1LE_1RB1LE_0LA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_333_23 : ~halts (TM_from_str "1RB1LF_1RC1RB_0LD0LC_1RG1RE_1LA0RG_---1LE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0RD0RC_1LG1LE_1RA0LG_---1RE_1RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_333_24 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RG_1LE0RD_0LE0LA_---1LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0LG_1RE0LD_0RE0RA_---1RA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
