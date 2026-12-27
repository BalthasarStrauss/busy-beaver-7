(* BEC7_475.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 475) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1RD---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1LD---_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_475_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_02 : ~halts (TM_from_str "1RB0RG_1RC---_0LC0RD_1LE1LF_1LC0RE_1LG1RF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0RC0LD_1RE1RF_1RC0LE_1RG1LF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_475_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0LE_0RB0RG_1LC1LF_---1LC_0RD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_475_04 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RE0RF_1RF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA1LD_1LE0LF_1LF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_475_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1LA0LG_0RG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_475_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_475_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LG_0LE1LF_1RA0LD_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_1LE0LG_1RF1LG_---1RB_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_475_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LC---_1RG1LF_1RA1LB_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_475_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0RE0LG_1LF0LE_1RA0LC_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_475_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1RG0LF_---1LE_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB1LF_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_475_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RD0LE_1RA0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_475_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LC0RC_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LC1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_1RA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_475_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LC0LF_0LG1LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_475_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LG0LF_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_475_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LA0LF_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_475_21 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1LE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1RE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_475_22 : ~halts (TM_from_str "1RB1LA_0LC1RG_---1LD_1RE0LD_0RE1RF_1LF0LA_1LG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_475_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LE---_0LF1LD_1RG1LE_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_475_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LA_0LF0LD_0LG0LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
