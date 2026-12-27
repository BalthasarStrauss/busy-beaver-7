(* BEC7_1065.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1065) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1065_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_0LE---_1LA1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1065_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RE1LA_1RC0LF_---1LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1065_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RG_1LF1LA_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1065_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RA_1LD0LB_1RF1LE_1RG0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1065_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RG0LE_1LA1LF_1LA0LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1065_05 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD1LF_1LA1LE_---1LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1065_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_1RF---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1065_07 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA1LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1065_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA1LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1065_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF1LD_1RE1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1065_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF1LD_0LE1LB_0RC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1065_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1065_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0110 *)
Lemma bec7_1065_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RG_1RE0RC_1RF---_1LA1LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LG_1LE0LC_1LF---_1RA1RF_1LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B F (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;1;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1065_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RG_0LA1LE_0LB1RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1065_15 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LG_1LA1LD_1LA0RE_0LD1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1065_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RA_1LE1RA_0RG0LA_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LA_1RE1LA_0LG0RA_1RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1065_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD---_1RE0RC_1LB1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD---_1LE0LC_1RB1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1065_18 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LD1RD_1LE---_1RG0LF_0RB0LG_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1065_19 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LD1LC_1LE---_1RF0LE_0RF0RA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1065_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC1LB_1RA0RF_1RD1RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC1RB_1LA0LF_1LD1LC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1065_21 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF1LD_0RD0LE_1RA1LE_1LD---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1065_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_0LE1LB_0RA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1065_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1RE0LC_0LB0RA_1RD0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1LE0RC_0RB0LA_1LD0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1065_24 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RA_0LE0LD_0RF1LC_1RG0RD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LA_0RE0RD_0LF1RC_1LG0LD_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
