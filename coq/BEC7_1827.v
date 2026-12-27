(* BEC7_1827.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1827) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1827_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0LD0LA_1LF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0RD0RA_1RF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1827_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RC_0LA1LD_1LG0LF_0RD0RB_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1827_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0LD1RA_1RE1RD_1LA0RD_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_0RD1LA_1LE1LD_1RA0LD_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1827_03 : ~halts (TM_from_str "1RB0LF_0LC---_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1827_04 : ~halts (TM_from_str "1RB0LF_0LC0LB_1RE0RD_1LB1RD_1RF1RG_---0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RB_1LE0LD_1RB1LD_1LF1LG_---0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1827_05 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LB1LG_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1827_06 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_1LE0LA_1RB1LE_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1827_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA0LD_0RE1LC_1RA0RD_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1827_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1827_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1827_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LA_1RE0RC_1LF1RD_1LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RA_1LE0LC_1RF1LD_1RA0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1827_11 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_1LE0RA_1RF0LE_0LB0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LG_1RE0LA_1LF0RE_0RB0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1827_12 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1RC1LE_1LA0LD_1LC1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1827_13 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1827_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0LC0RD_1RD1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1827_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1827_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1827_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1827_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RA0LA_0LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1827_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LA1RE_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1827_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LD1LA_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1827_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1827_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0LE0RD_1RC1LF_---0LA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1827_23 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1827_24 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1LG_1LE0RD_0LB1LD_1LA---_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.
