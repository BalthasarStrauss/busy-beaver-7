(* SBC7_19164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19164_00 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1RE_1RF1LC_---0LD_0RG1LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA0RF_1LD1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA0RF_1LD1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA0RF_1LD1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA0RF_1LG1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA1RE_1LD1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA1RE_1LD1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA1RE_1LD1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_0LE1LA_0LA1RE_1LG1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LF_0LE---_1RF0LG_0LE1RB_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RF_0LE1LA_0LA0RF_1LD0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RF_0LE1LA_0LA1RE_1LD0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19164_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RG_0LE1LA_0LA1RE_1LD1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19164_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_1LF0LE_1LA1LD_1LG0LD_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_1RF0RE_1RA1RD_1RG0RD_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19164_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LE_---0LC_1LF0LG_1RC0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RE_---0RC_1RF0RG_1LC0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
