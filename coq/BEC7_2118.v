(* BEC7_2118.v — 16 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2118) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_2118_00 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LD1LB_1RE0RG_0RF0RD_0RG---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1RD1RB_1LE0LG_0LF0LD_0LG---_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2118_01 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LD1LB_1LE1LC_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2118_02 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC1LA_0RE---_1LF1RE_1LE1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC1RA_0LE---_1RF1LE_1RE1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2118_03 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RG_1LE1RD_0RF0LE_0LB1RC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LG_1RE1LD_0LF0RE_0RB1LC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2118_04 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD0LE_1RE0RA_1LF1RD_1LC0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_0LD0RE_1LE0LA_1RF1LD_1RC0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2118_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RC_0LE0LD_1RA0LF_0LB1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LC_0RE0RD_1LA0RF_0RB1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2118_06 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LB_0RF0LE_1LD1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1RB_0LF0RE_1RD1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2118_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC0RE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2118_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2118_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2118_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LC1RC_1RE1LB_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0RD_0RC1LC_1LE1RB_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2118_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RE_1RA0LC_1LD0RF_1RE0RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0RD1LE_1LA0RC_1RD0LF_1LE0LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2118_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RC_1LE1RA_0LF0LD_0LA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2118_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1RB_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2118_14 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=01 d1=01 *)
Lemma bec7_2118_15 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB---_1LE0LB_1LF0LE_1RG0RB_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.
