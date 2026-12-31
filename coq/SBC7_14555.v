(* SBC7_14555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14555_00 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14555_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE0RB_0RF1LD_0LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14555_02 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE1RB_0RF1LD_0LA1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14555_03 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LA_1LE1LB_---1LF_1LB0RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0RA_1RE1RB_---1RF_1RB0LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14555_04 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LC_0LE---_0LF1LE_1RF1RB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14555_05 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14555_06 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LG---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RG---_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_14555_07 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD0LE_1LE0LB_1LG1LF_0RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14555_08 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE---_0LF0LF_0LG0LB_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14555_09 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE---_0LF0RD_0LG0LB_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14555_10 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE---_1RD0LF_0LG0LB_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14555_11 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE0LG_0LF0LF_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14555_12 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE0LG_0LF0RD_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14555_13 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE0LG_1RD0LF_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14555_14 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE1RC_0LF0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
