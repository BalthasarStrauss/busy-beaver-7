(* BEC7_1537.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1537) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1537_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LG0LF_0LC1LD_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1537_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LF_1RA1LC_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1537_02 : ~halts (TM_from_str "1RB1LA_0LC1RD_1RA0LB_1LA0RE_0RF1RE_1LB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_1LA0RB_1RA0LE_0LF1LE_1RB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1537_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF0RD_1LA0LD_0RC0RG_1LD1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LE_1LF0LD_1RA0RD_0LC0LG_1RD1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1537_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE1LC_0LF1RF_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LG0RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RA_0LF1RF_---0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RD_1LE0LA_0LA0LF_1LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RE_0LE---_1LG1RF_1RC0LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_0LE0LA_1RC1LF_1LE1RD_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1537_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0RE1RG_0LG0LF_1LE---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LC0LE_1RE1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LG0RF_0LD1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0RF1LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1537_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD---_0LE1RB_1LA1LF_0LG0LD_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_15 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RC_0LA0LD_1RF0RG_---0LE_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LC_0RA0RD_1LF0LG_---0RE_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1537_16 : ~halts (TM_from_str "1RB1LA_1LB0LC_1RD0LF_0RD0RE_1LE0LA_0LG1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_17 : ~halts (TM_from_str "1RB1LA_1LC0LE_---1LD_1LA0LA_1RF1LE_1RG0RF_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_18 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0RB_0LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_19 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LE0LD_0RB0RD_0LF1LA_1RG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1537_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LC1LG_1RF---_0LC1RC_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RC1RG_1LF---_0RC1LC_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1537_21 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_1RE0RB_1RF---_0RG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_1LE0LB_1LF---_0LG1LE_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_22 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0RE0RG_1LF0RE_0LF0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD1LC_0LE0LG_1RF0LE_0RF0RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1537_23 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1RC_1LE1RD_0LA0LE_0RG1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1LC_1RE1LD_0RA0RE_0LG1LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1537_24 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_0LE1LA_0LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
