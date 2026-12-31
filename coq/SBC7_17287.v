(* SBC7_17287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17287_00 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17287_01 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17287_02 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_03 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RE_1RG0LF_0LB0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_04 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RE_1RG0LF_0LB1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17287_05 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RG_0LF0LD_1RF1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17287_06 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1LA_1RC0LF_0LG0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17287_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1LA_1RC0LF_0LG0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_09 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_11 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_12 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RG0LF_0LB0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17287_13 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1RE_1RG0LF_1RC0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17287_14 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE0RA_1LA0RF_---0LC_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
