(* SBC7_19000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19000_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1RE---_1LF1LB_1RG0LE_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19000_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1RE---_1LF1LB_1RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19000_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19000_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD1LF_1RE0LD_1LB0RC_0LG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_0LD1RF_1LE0RD_1RB0LC_0RG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19000_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RD_0LA1RB_0LF---_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0LD_0RA1LB_0RF---_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19000_05 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RD_0LA1RB_0LF0LD_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0LD_0RA1LB_0RF0RD_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=110100 d1a=1 *)
Lemma sbc7_19000_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RA_0LE1LC_1RB0LF_1LC1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LA_0RE1RC_1LB0RF_1RC1RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19000_07 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19000_08 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC0RG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC0LG_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19000_09 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19000_10 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC1LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC1RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19000_11 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LC1LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RC1RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19000_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RG_1LA1RE_---0LF_1LC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LG_1RA1LE_---0RF_1RC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19000_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RG_1LA1RE_---0LF_1LC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LG_1RA1LE_---0RF_1RC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19000_14 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RF_0LA0LB_0LC---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
