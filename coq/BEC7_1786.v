(* BEC7_1786.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1786) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1786_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE1LD_1LC1LE_1RF0LD_---0RA_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE1RD_1RC1RE_1LF0RD_---0LA_0LC1RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1786_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1LE1RD_0LC0LE_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LB1LD_1RE1LD_0RC0RE_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1786_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD---_0RE1LD_1RF0LC_1RA1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD---_0LE1RD_1LF0RC_1LA1LG_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1786_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1LE_0RF0LC_1LC1LD_1RA1RD_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1786_04 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0RC_0LF1LE_0LA1LE_1RA---_0LG1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1786_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1786_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LB0RD_0RE1RD_1RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RB0LD_0LE1LD_1LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1786_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1LE1RD_---0RF_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1RE1LD_---0LF_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1786_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0LE1LD_0LB0LF_0RF1RF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1786_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA0RG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1786_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LG_1LA1RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE0LD_0RF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1786_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LA0LF_1LE1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1786_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD0RC_1RE---_1LF0LG_1RA1LG_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1786_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA0LC_0LD0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1786_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF0RD_1RE0LG_1LF0LE_1RA1LD_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1786_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1LB0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1786_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LA0LF_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LG0LF_1RC1LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1LF1LG_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1RF---_0RA1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1786_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LG_0LF1LG_0RA---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
