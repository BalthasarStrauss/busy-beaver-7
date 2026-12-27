(* BEC7_2015.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2015) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2015_00 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RD_1RE1RD_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LD_1LE1LD_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_2015_01 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LA_1LE0LD_1RA0RF_0RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RA_1RE0RD_1LA0LF_0LE0RG_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2015_02 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2015_03 : ~halts (TM_from_str "1RB1RG_0LC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2015_04 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_1RF1RG_---0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_1LF1LG_---0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2015_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RE1LD_1RB0LD_1LF---_0RF0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_0LE1RD_1LB0RD_1RF---_0LF0LA_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2015_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RA_1RE1RD_1LB0RD_0LB1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1LA_1LE1LD_1RB0LD_0RB1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2015_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_0RF0LE_0LG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_0LF0RE_0RG---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2015_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RE_0LD1LA_0RF1RC_0RD---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LE_0RD1RA_0LF1LC_0LD---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2015_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE1RC_0LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE1LC_0RF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2015_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_2015_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RG_1LC0LE_1LF1LE_1RA0LD_1RB0RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2015_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
