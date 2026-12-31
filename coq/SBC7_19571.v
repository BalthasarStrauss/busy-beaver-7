(* SBC7_19571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_00 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LE0RF_0RB0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LE0RF_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF---_0LG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF---_1LG0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF---_1LG0LA_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_05 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF0RB_1LG0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_06 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF0RG_0LE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_07 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF0RG_1LB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0LF0RG_1LE0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_1LF0RG_1LB0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LE0RF_0RB---_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19571_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LE0RF_0RG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LF---_0LF0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19571_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LF0RG_0LE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19571_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD0RE_1LE1LG_0LA1RB_1LC0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD0LE_1RE1RG_0RA1LB_1RC0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
