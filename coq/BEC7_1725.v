(* BEC7_1725.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1725) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1725_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RE_1RE0LD_0LF0LG_1RB1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LE_1LE0RD_0RF0RG_1LB1RA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1725_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA0LF_1RC0LE_0RG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA0RF_1LC0RE_0LG1RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1725_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RA_0LD1LB_0RG0RF_0RE1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD1LA_0RD1RB_0LG0LF_0LE1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0LC_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1725_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_1RA0RE_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1725_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RC_0LF0LD_1LB0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1725_06 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RC_0LD0LB_1RF1RG_1LB0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LC_0RD0RB_1LF1LG_1RB0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1725_07 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE1LD_1RA0LA_1LE1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1725_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0RB---_1LA0LG_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0RB---_1LG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_1LB---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1725_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LE0LG_0RF---_1LA0LF_0LE1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1725_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_0LE---_1RF1LC_1LA0LD_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1725_13 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG0RD_0RF1RE_0LA0RE_0LB---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1725_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_0RF0LG_1LA0LG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1725_15 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LE1RD_0RC1RD_0RA0LF_0LE0RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RE1LD_0LC1LD_0LA0RF_0RE0LB_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1725_16 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0LE1LG_0LA1LE_0LE0LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_17 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_0LE0RD_1RC1LB_1LG0LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1725_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LE1LD_1RE1RA_1LA0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1725_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RG_1LE1RD_---0LF_1LA0LD_0LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1725_20 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RG_1LE1RD_0LA0LE_1LA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LG_1RE1LD_0RA0RE_1RA0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1725_21 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_0LE---_1RF0LF_1LG1LD_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_22 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1RD_1RE1LD_0RF0RE_0LB0LD_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1725_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1RD_1LA0RE_1RF---_0LA1RF_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1LD_1RA0LE_1LF---_0RA1LF_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1725_24 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
