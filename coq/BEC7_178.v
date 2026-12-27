(* BEC7_178.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 178) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_178_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_1LE0LF_0RD0LD_1LG---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_178_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RB_0LE1RC_1LF0LG_1RA0LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LE1LG_1LF---_0LD0LG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_178_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RG_0LE0LC_1LF0LD_1RG1LD_---1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_178_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LE_1LF0LD_1LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_1LF0RC_1LG0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_178_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF0LF_0RC1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_178_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_178_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LG1LE_0LC0RF_0RA1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LA1LE_0RF1RC_1LC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LC0LF_0RE1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_178_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_---1RE_0LG0LC_0LE1RA_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_178_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1LG1RE_---0LC_0LD1LA_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_178_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_0LF1LE_0LG1RF_1RB1LC_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RG_1LE0LF_---1RF_1LA1LD_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RG_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_178_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RG_0LE0LD_1RE0RB_0LB1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LG_0RE0RD_1LE0LB_0RB1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_178_17 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RA_1LE0RD_0LE0LA_0RG0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LA_1RE0LD_0RE0RA_0LG0RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_178_18 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RD_0RE0LA_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0LD_0LE0RA_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_178_19 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RE1LD_0RA0LF_1RB1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=011 *)
Lemma bec7_178_20 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_1LE---_0LA0LF_0LD0LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_1RE---_0RA0RF_0RD0RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F D [0] [0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_178_21 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RC_1LE1RC_0LA1LE_0LB1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_178_22 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_0LE1LD_1RG0LA_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_178_23 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RD_1LE0RG_1RF0LE_0RC1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LD_1RE0LG_1LF0RE_0LC1LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_178_24 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RG_1RF1RE_1RC---_1LB1RF_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LG_1LF1LE_1LC---_1RB1LF_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
