(* SBC7_19133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_00 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_0LC1RB_1RA---_1LF1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_01 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_0LC1RB_1RA---_1RG1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_02 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC0RF_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_03 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC0RF_---1RA_0LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_04 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC0RF_---1RA_0LA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_05 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RB_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_06 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RB_---1RA_0LA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_07 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RB_---1RA_1LG1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RD_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_09 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RD_---1RA_0LA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_10 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RD_---1RA_1LG1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RF_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19133_12 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LC1RF_---1RA_0LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19133_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE1LD_0LC1RG_0RB---_0RD1LD_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19133_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD0LB_1LE0RF_1RA1LB_1RD1LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD0RB_1RE0LF_1LA1RB_1LD1RE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
