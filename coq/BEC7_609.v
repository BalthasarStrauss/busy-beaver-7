(* BEC7_609.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 609) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_609_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_1LE0RC_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_609_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_---0RE_0RF1LF_0LG0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_609_02 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RB_1LA0LD_0LF1RF_0RB---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LB_1RA0RD_0RF1LF_0LB---_0RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0RC_1RE1RC_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0LC_1LE1LC_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_609_04 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0LE_0RF1LC_1RD0LC_1RA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0RE_0LF1RC_1LD0RC_1LA0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_05 : ~halts (TM_from_str "1RB1RA_0LC1LF_1LE1LD_0LC0LG_1RF0LE_0RF0RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_06 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RB1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LB1LG_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_609_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LB_1LF0LC_1LA1LG_1LE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_609_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF---_0RG1RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF---_0LG1LF_1RA1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_609_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RD1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LD1LF_0LG1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_0LA1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_0RA1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_609_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_609_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RE0RF_0RG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LE0LF_0LG---_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_609_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RE1LD_0LE0LD_1LB1LA_1RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LE1RD_0RE0RD_1RB1RA_1LG1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_609_15 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RE_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LE_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_609_16 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1LF1RF_0RG1LA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1RF1LF_0LG1RA_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_609_17 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0LE1RF_0RG---_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0RE1LF_0LG---_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_609_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD1RC_0RB0LD_0LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD1LC_0LB0RD_0RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_609_19 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD1RG_1LE1RD_1LF0LE_0RA1LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD1LG_1RE1LD_1RF0RE_0LA1RE_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_20 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE0LD_1LC---_0LF0LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_609_21 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1LG_0LE0RD_0LA0LF_1RG0LB_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_22 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RB1RF_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LB1LF_0LG1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_23 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RE1RF_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LE1LF_1RD1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_609_24 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
