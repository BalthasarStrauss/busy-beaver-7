(* SBC7_14490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0RE0RC_1LD0LF_1LB---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_0LE0LC_1RD0RF_1RB---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14490_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE0RA_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE0LA_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14490_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE0RC_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE0LC_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14490_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE0RD_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE0LD_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE1LB_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE1RB_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE1LB_1LF0LD_---1RC_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE1RB_1RF0RD_---1LC_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE1LB_1LF0LD_---1RE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE1RB_1RF0RD_---1LE_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_1RE1RE_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_1LE1LE_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA1LD_0RE1LB_0LD0LF_1RE---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA1RD_0LE1RB_0RD0RF_1LE---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14490_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA1LD_1RE1RE_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA1RD_1LE1LE_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14490_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA1RD_---1LE_0LA0LF_1LB0RC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA1LD_---1RE_0RA0RF_1RB0LC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14490_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA1RD_---1LE_1RB0LF_1LB0RC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA1LD_---1RE_1LB0RF_1RB0LC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14490_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0LF1RE_0RF---_1RA0RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14490_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0RE1RD_1RA0RF_0LE---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14490_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0RE1RD_1RA1RF_1RB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.
