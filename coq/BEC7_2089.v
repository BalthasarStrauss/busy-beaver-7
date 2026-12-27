(* BEC7_2089.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2089) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_0LF1RC_1RG1LF_1LG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2089_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RB_1LG0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2089_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC1LF_0LC0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2089_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF1RC_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF1LG_1LF0LA_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2089_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1RA1LE_0LF1RC_1LC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_---1LE_---0LF_1RG1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LF1LE_---0LF_1RF0LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1RA1LE_0LG0LF_0RE1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RG_1RE1RD_1LF0RE_0LF0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LG_1LE1LD_1RF0LE_0RF0RA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB0RG_0RE1RD_1LF1RE_0LA0LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RB0LG_0LE1LD_1RF1LE_0RA0RF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1LE0RD_0LE0LA_1RD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LG_1RE0LD_0RE0RA_1LD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0RE1RD_1LF1RE_0LA0LF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_0LE1LD_1RF1LE_0RA0RF_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD0LA_1RF1LF_---0RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD0RA_1LF1RF_---0LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD1LA_1RG0RF_0RC1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD1RA_1LG0LF_0LC1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2089_15 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LB_1RE---_0LF1LE_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RB_1LE---_0RF1RE_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_16 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD1RG_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0RD1LG_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2089_17 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0LG_0LE1LG_1RF1LE_0RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2089_18 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_0RE1RC_0RF---_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_0LE1LC_0LF---_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2089_19 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0RF_1LA0LD_0RG0RC_1LD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0LF_1RA0RD_0LG0LC_1RD1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2089_20 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LG_0RD1RE_1LE1LB_1RD0LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2089_21 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_1LE1LB_1RF1LE_1RG0RF_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2089_22 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0LD_0LE---_1LA0LC_1RC0RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_2089_23 : ~halts (TM_from_str "1RB1LC_0RC0LD_0RD0RF_1LD0LE_0LA0LC_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_0LD0LF_1RD0RE_0RA0RC_0LG1LA_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2089_24 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LF0LG_0LG0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.
