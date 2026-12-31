(* SBC7_20060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_20060_00 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB---_0RE1LD_0LF1LC_1RF1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_20060_01 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB1RG_1RE1LC_1RD1RF_0RA0RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20060_02 : ~halts (TM_from_str "1RB1RB_1RC0LD_0LB1RG_1RE1LC_1RE1RF_0RA0RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_03 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LC_1RF0LC_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20060_04 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LC_1RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_05 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF0LC_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_07 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD1LE_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_08 : ~halts (TM_from_str "1RB1RB_1RC0LG_0RD1LB_1LE1RC_0LF0LA_---1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_0LD1RB_1RE1LC_0RF0RA_---1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20060_09 : ~halts (TM_from_str "1RB1RB_1RC0LG_0RD1LB_1LE1RC_0LF1RC_---1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_0LD1RB_1RE1LC_0RF1LC_---1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20060_10 : ~halts (TM_from_str "1RB1RB_1RC0LG_1LD0RA_1LE0LD_0LA0LF_1LC0LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_1RD0LA_1RE0RD_0RA0RF_1RC0RB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20060_11 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20060_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20060_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20060_14 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
