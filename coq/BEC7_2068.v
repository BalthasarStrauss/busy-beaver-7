(* BEC7_2068.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2068) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_0LB1LE_0LF1LA_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_1LE1LC_1LF1RC_1LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2068_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG0RE_0LF---_1RE1LC_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1LF1RF_1RC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_1LF1LA_1LB---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LE0RC_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2068_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LG_1LF0LE_1LA1LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_1LF1RE_0RD0LA_---0LG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LA1LE_0LG1LF_1RG---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LG0LF_0RE---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2068_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LF0LF_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2068_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF0RA_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2068_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LG1LE_0LF0RD_1LD0LF_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2068_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1RF1LE_1LF---_1LB0LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_0RE1RD_1LF1RE_0LA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_0LE1LD_1RF1LE_0RA0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD---_1LE0RD_0LE1RF_0LA1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD---_1RE0LD_0RE1LF_0RA1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_16 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RE_1LC---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0LE_1RC---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_17 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RG_0RE1RD_1LF0RE_0LF1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LG_0LE1LD_1RF0LE_0RF1RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2068_18 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LE1LA_---1LE_1RF0LC_1RA0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2068_19 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1RF0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2068_20 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RC_1RE1RC_0LA1LE_0LB1LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2068_21 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LA1RA_0RG0LF_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_1RA1LA_0LG0RF_1RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2068_22 : ~halts (TM_from_str "1RB1LC_0LA1RG_0RD0LE_1LF1LE_0LD---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2068_23 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RE0RD_1LB1RD_1RF1RG_---0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RB_1LE0LD_1RB1LD_1LF1LG_---0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2068_24 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB1RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.
