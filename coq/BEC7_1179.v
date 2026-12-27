(* BEC7_1179.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1179) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RB_1LE1RD_0RC0LE_0LE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LB_1RE1LD_0LC0RE_0RE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_01 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RF_1LE1RD_0RC0LE_1LE0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LF_1RE1LD_0LC0RE_1RE0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1179_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_1LE0LD_0RB0LD_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_1RE0RD_0LB0RD_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1179_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE---_1LF1RE_0LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_0LE---_1RF1LE_0RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1179_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1LE1RD_---1RF_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1RA0LF_1LG1LA_1LC1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RD1LB_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1179_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE1LF_0RF0LC_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF1LG_1LA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1179_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_1LA1LF_1LG0LF_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1179_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LE1LA_0LF1RC_1LG---_1RE0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1179_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA0LC_0LD1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1179_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1RC_0LD0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1179_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF0LD_1RE1RE_1LF0LG_1RA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1179_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE1RE_1LF0LE_1LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1LF0LG_1LA1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB1LF_1LG0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LA0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_1LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF0LG_1LC---_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1179_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LF_0RE1LC_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE1LF_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1179_22 : ~halts (TM_from_str "1RB1LA_0LC1RG_---0LD_1RE1LD_1RF0RE_1LF0LA_1LG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1179_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE---_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1179_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0LE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
