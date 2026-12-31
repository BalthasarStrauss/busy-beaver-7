(* SBC7_19269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19269_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RG_0RE---_0LF0LF_1LG0RA_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19269_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RG_0RE---_1LD0LF_1LG0RA_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_19269_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_0RD1LE_1LF0RB_1RF1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19269_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD0LA_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19269_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RF_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LE_1LC0RF_1LC1RB_1LD1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LE_1LC0RF_1LC1RB_1LE1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_0LE0LF_1LF0RE_0LB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_---0LB_0LB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_---0RC_0LB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_0RC0LB_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_0RC0RC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_0RE0RC_0LB0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19269_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LF_1LE0LF_1RG0RC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19269_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0LE1LD_0LF1LF_1RF0RG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
