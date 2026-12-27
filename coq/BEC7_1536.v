(* BEC7_1536.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1536) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE0LF_1LF1RF_0RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE0RF_1RF1LF_0LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1536_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0LB0RG_1RA---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0RB0LG_1LA---_0LE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1536_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE0RD_0RC1RC_0LE1LF_1LA1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE0LD_0LC1LC_0RE1RF_1RA1LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1536_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0RE1LB_1RB1RD_1RA0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0LE1RB_1LB1LD_1LA0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_1536_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RA1LD_0RE1RF_0RC1RE_1LC0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1LA1RD_0LE1LF_0LC1LE_1RC0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1536_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_1LE0LD_1RB0RF_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_1RE0RD_1LB0LF_1LA0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RC_0LD0LE_1RF1RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LC_0RD0RE_1LF1LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_07 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1LA_1LA0LD_0RF---_1LC1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_0LD1RA_1RA0RD_0LF---_1RC1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RE_0RF1RE_---1RD_1LG0RF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LE_0LF1LE_---1LD_1RG0LF_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_10 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1RE1RG_0RF1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1LE1LG_0LF1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA0RG_0RD1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LB_1LF0LG_1RA1RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1536_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF1LG_1RA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LE_1LG0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LE1RD_1LA---_0RF0LF_0LG0RD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LF0LD_1RE1LG_1LA0RE_0RE0LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LF0LF_1RG1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LB0RB_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RA1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LC0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1536_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LG0LF_1RF1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0RF1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1536_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RC1LF_1LG0LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
