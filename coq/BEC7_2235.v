(* BEC7_2235.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2235) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2235_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LB1LC_1RA0LE_0RG0RF_0LA1RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2235_05 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_1LB0LE_1RE1RD_0LG1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RC_1RB0RE_1LE1LD_0RG1LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2235_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LB0LD_1RD1RE_0LG0RG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RB0RD_1LD1LE_0RG0LG_1LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2235_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LB0LD_1RD1RE_0LG0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_1RB0RD_1LD1LE_0RG0LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2235_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE0LG_0RB1RE_0LE1RA_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE0RG_0LB1LE_0RE1LA_0LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2235_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE0LG_0RB1RE_0LE1RA_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE0RG_0LB1LE_0RE1LA_0LF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2235_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0RE0LG_0RC1LA_1RG1RA_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=001 *)
Lemma bec7_2235_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RB1LG_1RD1RB_0LE1RA_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0LB1RG_1LD1LB_0RE1LA_0RE1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [0] [1] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2235_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1RD_1RA1LE_1LB0LE_0LD0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LF1LD_1LA1RE_1RB0RE_0RD0LG_1LB1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2235_16 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0LD_1LC1RC_0LF1LE_1RA1RD_0RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2235_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_0LE1LB_0LC---_1RA0LB_0RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2235_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_0LE1LB_0LC---_1RA0RE_0RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2235_19 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_1LE0RF_1RF0LB_0LA0RD_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2235_20 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE0LG_1RF1LC_0RF1RA_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2235_21 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE0LG_1RF1LC_0RF1RA_1RB1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2235_22 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE0LG_1RF1LC_0RF1RG_1RB1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2235_23 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE1LB_1RF1LC_0RF1RA_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2235_24 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE1LB_1RF1LC_0RF1RA_1RB1RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
