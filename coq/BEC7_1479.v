(* BEC7_1479.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1479) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1479_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RC_0LD0LE_1RF1LE_---1RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LC_0RD0RE_1LF1RE_---1LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RC_0RE0LD_1LC1RF_1LB0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LC_0LE0RD_1RC1LF_1RB0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_02 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1479_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LB_0RE1RD_0RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0RB_0LE1LD_0LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1479_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_0RE1RD_1LF1RE_0LG0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1479_05 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RF_1LE0RD_0LE1LA_1LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LF_1RE0LD_0RE1RA_1RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1479_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RF_1LF0LG_1RA0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LF_1LA0LF_1LE0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1479_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LE_1LG0RC_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LG0LF_1LE0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1479_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1RC_0LD0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1479_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_1LE1LF_1RA0LG_0LE0RF_---1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1479_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LD0RB_0RE1LG_1LF0RD_0LG---_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1LF1LG_0RB---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1479_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RD0LE_1LA0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1479_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0LC1LC_0RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1LC0RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1479_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LF1LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LE_0LG0LF_0RF1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RA1RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1479_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LG_1LA0LF_0RE1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1479_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1LE0LF_0LC0RD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1479_23 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RG1RD_1LE0RF_0LE1LA_0RD1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LC_1LG1LD_1RE0LF_0RE1RA_0LD1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1479_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1RD_0LF1RA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
