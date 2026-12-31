(* SBC7_14695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RE_1LE1RF_0LB1RG_0RE0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RE_1LE1RF_0LB1RG_0RE1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE0LG_0LB0RA_0LG---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB0RA_0LF0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB0RA_0LG---_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB0RA_0LG---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RB_0LB0RA_1LF0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RG_0LB0LE_0LE---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_14695_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0RE_0LA1LE_0RB0RF_1RE0LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C E [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14695_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD1RE_1LG0LE_0RF1LF_0LA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LF_1LE0LG_1RG0LB_0LB---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LG_1LE0LE_0RA0RF_1RE1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0RD_0LE0LG_1LF0RE_0LB0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0RE_0LE0LG_0LF0RF_1LG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14695_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0RF_1LE0LG_1LG0LB_0LE---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
