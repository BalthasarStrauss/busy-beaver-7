(* SBC7_14449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14449_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_0LF0LC_0RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14449_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LB0LE_0RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14449_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14449_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RD_1LF0LE_0LG0RB_1RE---_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14449_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RE_1LA1LE_0RC0LE_---1RB_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LE_1RA1RE_0LC0RE_---1LB_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_14449_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_0LE0RE_1RA1LC_0LD1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_0RE0LE_1LA1RC_0RD1RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_14449_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_0LE0RE_1RA1LC_1LC1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_0RE0LE_1LA1RC_1RC1RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14449_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_1LA1LE_0RF0LC_---0RA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_1RA1RE_0LF0RC_---0LA_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14449_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_0LF1LC_0LA0RB_1RB0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_0RF1RC_0RA0LB_1LB0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14449_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA1LE_0RF0LC_---0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA1RE_0LF0RC_---0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14449_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LG_1LF1LE_0LC0LD_1RA---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RG_1RF1RE_0RC0RD_1LA---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14449_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RD_1LA1LE_0RF0LC_---0RA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LD_1RA1RE_0LF0RC_---0LA_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14449_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RD_1LA1LE_0RG0LC_---1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LD_1RA1RE_0LG0RC_---1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14449_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RB_0RE0LA_0LF---_0LA1RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14449_14 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD0LE_1LE---_1LF1RB_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD0RE_1RE---_1RF1LB_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
