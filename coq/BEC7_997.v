(* BEC7_997.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 997) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_997_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RB1RF_1LD0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LB1LF_1RD0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1LB0RF_1RA0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1RB0LF_1LA0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_997_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1RD_1RG0LB_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_1LG0RB_0RE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RG_0RF1RD_1LA1RE_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LG_0LF1LD_1RA1LE_0LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LF1RE_0RG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RF1LE_0LG1LF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC1LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC1RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_997_06 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RC_1LA1LE_1LF1LC_1LG0LF_1RC0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_997_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0RE1LC_0LB1RA_1RG1RE_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0LE1RC_0RB1LA_1LG1LE_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_997_08 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LE_0RA0LC_1LF1RG_0LD1LE_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_997_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RD_1LB0LE_0LG0LB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_1RE1LD_1RB0RE_0RG0RB_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_997_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE1LB_1RA1LF_1RC0LF_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE1RB_1LA1RF_1LC0RF_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LA_1LA0LG_1LF0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG1RF_1LG0RB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_997_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1LG0RE_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_997_14 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RG0LE_1RB1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_997_15 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RB_1LE0LD_1LF1LB_1RF0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LB_1RE0RD_1RF1RB_1LF0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_997_16 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0RE0LD_0LC1RF_0RG1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0LE0RD_0RC1LF_0LG1LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_997_17 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0RB0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_997_18 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RC_0LD0LE_1RG0LF_1RE1LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LC_0RD0RE_1LG0RF_1LE1RE_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_997_19 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0RF1LE_1LD0LE_1LA0RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0LF1RE_1RD0RE_1RA0LF_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_997_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LE0LE_0LF1LC_1RG0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RE0RE_0RF1RC_1LG0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_997_21 : ~halts (TM_from_str "1RB0LA_0LC---_1LA1LD_1RE0RF_1LG1RF_0RD0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RA1RD_1LE0LF_1RG1LF_0LD0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_997_22 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RE1LA_1RE---_1RF0RC_1LG1LE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LE1RA_1LE---_1LF0LC_1RG1RE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_997_23 : ~halts (TM_from_str "1RB0LA_0LC1LD_1LG0LD_1LE0RF_0RD1LB_1RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RD_1RG0RD_1RE0LF_0LD1RB_1LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_997_24 : ~halts (TM_from_str "1RB0LA_0LC1RC_1RE0RD_0RE---_0LF0RB_1LG1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_1LE0LD_0LE---_0RF0LB_1RG1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.
