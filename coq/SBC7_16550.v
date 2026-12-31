(* SBC7_16550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RA1LD_1LE0LF_1RD---_1RB0LG_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_1LA1RD_1RE0RF_1LD---_1LB0RG_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16550_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_0RB1LF_1LB0RF_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE0RD_0LB1RF_1RB0LF_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_1LE1LF_1LB0RF_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE0RD_1RE1RF_1RB0LF_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16550_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA0RD_0LA0LE_1RF---_0RB0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA0LD_0RA0RE_1LF---_0LB0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA0RD_0LA0LE_1RF---_0RB0LD_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA0LD_0RA0RE_1LF---_0LB0RD_0RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA1RD_0RE0LC_0LF1LF_0RB---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA1LD_0LE0RC_0RF1RF_0LB---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LD0RC_1RE1LF_0RB0LC_1RA0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_1LA0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16550_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1LD_0RB0LC_1RD1LF_0LD1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RE1RD_0LB0RC_1LD1RF_0RD1LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1110 d1a=1 *)
Lemma sbc7_16550_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RE0LD_1RE0LE_1RF0LB_1RA1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;0;0] [0] [1;1;0;0] [1;1;1;0] [0;0;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1110 d1a=1 *)
Lemma sbc7_16550_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RE0LD_1RE0LE_1RF0LB_1RA1LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;0;0] [0] [1;1;0;0] [1;1;1;0] [0;0;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RF0LD_1LE0LB_1RF1RA_0LE0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16550_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE0LB_1RF0LE_1LB0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16550_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE0LB_1RF1RG_0LB0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
