(* BEC7_669.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 669) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RF1LE_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LF1RE_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_669_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LD0LE_0RF1RB_1RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RD0RE_0LF1LB_1LE0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_669_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA1LC_1LF0RB_---0LA_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_669_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RA1RF_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LA1LF_0LG---_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_669_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LD1LE_1RA0RF_1LB0LB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LC_0RD1RE_1LA0LF_1RB0RB_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_669_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_1LE0LD_0RF0LC_1LG0RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_1RE0RD_0LF0RC_1RG0LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_669_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD1RF_1LE1RD_0RC0LE_0LB0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD1LF_1RE1LD_0LC0RE_0RB0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_669_07 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RF_1LE0RD_0LE1LA_0RB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LF_1RE0LD_0RE1RA_0LB---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_08 : ~halts (TM_from_str "1RB0RG_1RC1RG_0RD---_1LE1RA_1LF1RE_0RD0LF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_0LD---_1RE1LA_1RF1LE_0LD0RF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_0LE---_1LF0LE_1LA1LC_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_0RC0RE_1LF1LG_0LG---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_669_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RF0LG_0RC1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_1RG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RB---_1RA0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_669_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1LC0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_669_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RA1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_669_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LG_1RA0LF_1LD1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LG0LF_1LE1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_669_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LC0LF_1RB1RA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_1LE0LF_1RC1LF_1RA0LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_669_20 : ~halts (TM_from_str "1RB1LA_0RC0LC_1RD1LE_0LA0RD_1LC0LF_0LC1LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_669_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LE_1LC1LA_1RA0LF_1RA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_669_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1LF_0LF1LA_0LG---_1RB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_669_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1RC1LE_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_669_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LD0LE_1LF1LG_1LA---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
