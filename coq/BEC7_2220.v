(* BEC7_2220.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2220) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2220_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1LF_1RC0RB_1LD0LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2220_01 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LC_1RE1LF_1RE0RB_1LD0LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_02 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1RD_0LE1RE_1RA1LF_1LC1LD_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_03 : ~halts (TM_from_str "1RB---_0LC0RG_0LE0LD_0LE1LD_1RF1LE_1RB0RC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1LD_1LC1LE_0LF1RF_1RA1LD_1RE0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2220_07 : ~halts (TM_from_str "1RB---_0LC0RG_0LF1LD_1RE0LD_1LC0RE_1RA1LB_1LC0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_08 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0LD_0LE1LD_1RF1LE_0LF0RC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_09 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0LD_0LE1LD_1RF1LE_1RB0RC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2220_10 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_1LE0RD_1RC0LE_0RG0LC_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RF1LD_1RE0LD_1LC0RE_0LG0RC_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1LF_0LB---_0LC1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1LF_0LF---_0LC1RC_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_13 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1LF_0LF1LF_0LC0RC_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1LF_0LF1RC_0LC0RC_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_15 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1RF_0LB---_0LC1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_16 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE1RE_0LF0LD_0LC1LF_0RC0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2220_17 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1RE0LD_0RF0LC_1LG0RE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LA1LD_1LE0RD_0LF0RC_1RG0LE_1RD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2220_19 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LD_1LE0RD_0RF0LG_1RA0LC_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LD1RD_1RE0LD_0LF0RG_1LA0RC_1LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2220_20 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_1LE0LD_1LC0RB_1RE0RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LF0RD_1RE0RD_1RC0LB_1LE0LG_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2220_21 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_1LE1RB_1LC0RB_1RE0RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LF0RD_1RE1LB_1RC0LB_1LE0LG_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2220_22 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_1LE1RB_1LC0RB_1RE1LD_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LF0RD_1RE1LB_1RC0LB_1LE1RD_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2220_23 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_1RE1LG_0LB0RF_0LC0RF_1LC1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
