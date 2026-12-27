(* BEC7_1951.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1951) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1LB_0LA1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1RD_0LA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_02 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_1LE1LG_0RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1RC_0LE0LD_1RE0RF_1LD0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1LC_0RE0RD_1LE0LF_1RD0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1951_04 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0LD_1LE---_1LA0LF_0LE1RG_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1951_05 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA1LB_---0RE_1LG1RF_1RE1RA_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA1RB_---0LE_1RG1LF_1LE1LA_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1951_06 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE1LG_1RF0LE_0RF0RB_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1951_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1LG_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB1RD_---1RC_1LF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB1LD_---1LC_1RF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD1RC_1LE1RD_0LA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LD1LC_1RE1LD_0RA0RE_---0LG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_0LF---_1RG1LE_1LG1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF1RB_1RD1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_0RG1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1951_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_1RB1RG_0LG1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1951_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1RG0LF_1LE---_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1LB1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1951_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RD1LE_0LF1RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1951_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0RE1LC_1LD0LF_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1951_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LA1LE_0LF1RC_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LA1LE_0LF0RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF0RA_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LB1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1951_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LF1LC_0LD1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1951_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1LA0LG_1RD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1951_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RD0LG_1RD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.
