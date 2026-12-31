(* SBC7_17331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17331_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF0LE_---1LD_1RA0LG_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17331_01 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF0LE_---1LD_1RA0LG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17331_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF1LE_---0RB_1RA0LG_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17331_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF1LE_---0RB_1RA1RC_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17331_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF1LE_0RB0RB_1RF1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17331_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1LF1LE_1RD0RB_1RF1RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17331_06 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RD1RE_1RB1LF_0RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17331_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RD1RE_1RB1LF_0RB0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17331_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RD1RE_1RB1LF_0RB0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17331_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RG0LE_---0LF_0RD0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17331_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RG0LE_---0LF_0RD1RC_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17331_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RE_0LF0LE_1RA1LC_0LB1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LE_0RF0RE_1LA1RC_0RB1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17331_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RE_1RD1RE_1RB1LF_0RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17331_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LA_---0LE_0RF1LF_0LA0RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17331_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LA_---0LE_0RF1LF_0LA0RB_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
