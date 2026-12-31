(* SBC7_14855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_00 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RA_1RE0LD_1LF---_1RD0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_14855_01 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LB_1RE1LB_---1RF_1LC0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_02 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LF_0LE0RB_1RB1LC_0RA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0RF_0RE0LB_1LB1RC_0LA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14855_03 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA0LG_0LF---_1LC0RE_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA0RG_0RF---_1RC0LE_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14855_04 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA0LG_0LF---_1LC1LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA0RG_0RF---_1RC1RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14855_05 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA0LG_0LF---_1LC1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA0RG_0RF---_1RC1LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14855_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RE1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LE1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14855_07 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RG1LC_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LG1RC_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14855_08 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_1LF---_0RB0RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_1RF---_0LB0LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_09 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RE_0LF0LB_1LC0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LE_0RF0RB_1RC0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_10 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RE_0LF0LB_1LC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LE_0RF0RB_1RC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_11 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RE_0LF0LB_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LE_0RF0RB_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14855_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RE_0LF1RD_1LC1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LE_0RF1LD_1RC1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14855_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RE_0LF1RE_1LC1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LE_0RF1LE_1RC1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14855_14 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RG_1LA---_1LF0LE_0LB1LD_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LG_1RA---_1RF0RE_0RB1RD_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
