(* BEC7_1072.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1072) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0RG1LF_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1RC0LF_0RD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_---1LF_0LA1LE_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_03 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LD0LE_1LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1072_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RC_0LD1LA_1LE1RF_0RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LC_0RD1RA_1RE1LF_0LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1072_05 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1LG_0LE0RD_0LA1RE_0LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_06 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LD1RC_1RD1RE_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0RD1LC_1LD1LE_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1072_07 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LG0LD_1LE---_1RF1LD_0RC0RF_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_08 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF0RB_1RE1LD_0RB0RE_0LG0LA_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1072_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LD0LB_1RE0LE_0LG1RF_0LA0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1072_10 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1LD_1RC1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1RD_1LC1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1072_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1LG_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1072_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1072_13 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA0LD_1LE1RE_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1072_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG1LE_1RF1LG_1LA0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1072_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0RE1LD_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1072_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_1RC1LE_0LF1RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1072_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1RE_0LF---_1RC1LC_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1072_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RC1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1072_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LF_0LG1RE_0LC---_0LD1LA_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1072_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_0RF1LG_0LG0LC_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1072_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE1LG_1LF0LE_1LA1LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1072_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RG_0LE0LC_1LF0LE_1LA1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1072_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LG_1LF0LE_1RA1LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1072_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0RF_1LF0LG_1LA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
