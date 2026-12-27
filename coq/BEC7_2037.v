(* BEC7_2037.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2037) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2037_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0RD_---1LB_1LF1LG_1LA0RC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_2037_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LE_0RE0RC_1LE1RA_0LB0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RE_0LE0LC_1RE1LA_0RB0RG_1RB1RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;1] [1;0] [0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1LE1RD_0LA0LE_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LG_1RE1LD_0RA0RE_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RG_1LE1RD_0LA0LE_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LG_1RE1LD_0RA0RE_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2037_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RC_1LA0LA_1LB0LD_0LG1LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2037_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LD1LC_1RB0LC_0RF1RA_0LA0RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2037_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LG_0LC---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2037_07 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2037_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RC_1LE1RE_1LF1RG_0LF0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LC_1RE1LE_1RF1LG_0RF0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2037_09 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LG_1RE---_1LF1RE_0LG0LF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0RG_1LE---_1RF1LE_0RG0RF_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_2037_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC0LD_1RA0LF_1RB0LA_---1LD_1RE1LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2037_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE1LD_1LC1LF_1RA0RE_0LB---_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_0LE---_0LB0LE_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2037_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_---1LF_1LC0LA_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2037_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1LC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2037_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RB_0RB0RE_0LF---_1RA0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2037_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1LG_0RB---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2037_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE0LG_1LA---_0RB1RA_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2037_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RG0LD_0LE0LC_0LF0RA_1RF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LG0RD_0RE0RC_0RF0LA_1LF0LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2037_19 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_0RE1LB_1RA0RF_0LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_0LE1RB_1LA0LF_0RG0LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2037_20 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD1RC_1LA1RD_1LF1RE_1LB0LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD1LC_1RA1LD_1RF1LE_1RB0RF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LC_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LC_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2037_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2037_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF0LC_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
