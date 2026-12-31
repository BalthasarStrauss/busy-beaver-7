(* SBC7_15847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15847_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LC_1LC0RG_1LF---_0LD0LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RC_1RC0LG_1RF---_0RD0RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF0RG_0RB0LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF0RG_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF0RG_0RB0LF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_05 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_06 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15847_07 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_09 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RE_0RF1RG_0RB0LF_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RG_0RF1RC_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15847_11 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LD_1RC1RG_0RF1RC_0RB0LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15847_12 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_1LC0RG_1LF---_0LD0LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_1RC0LG_1RF---_0RD0RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15847_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LA_1LC0RG_1LF---_0LD0LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RA_1RC0LG_1RF---_0RD0RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15847_14 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_1LC0RG_1LF---_0LD0LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_1RC0LG_1RF---_0RD0RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
