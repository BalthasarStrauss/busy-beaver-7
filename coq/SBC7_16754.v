(* SBC7_16754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16754_00 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RG1RD_0LE---_0RA1LF_0LC0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_01 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_02 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_04 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0LC_1LE1RG_1LA0RC_---1RC_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16754_05 : ~halts (TM_from_str "1RB1RC_1LA0LF_1LF1RD_0RE0RA_1LC1RA_1LG0LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16754_06 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RE0RD_0RC---_0RB0LG_0LA1LE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_16754_07 : ~halts (TM_from_str "1RB1RC_1LA0LG_1LD1RD_1LE0RA_0LA1LF_---0LB_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RG_1RD1LD_1RE0LA_0RA1RF_---0RB_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [1;0;1] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;0;1;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16754_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_---0RD_1LE0RG_0LF0LG_1RD0LB_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_0LE0LE_1LF0RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_0RE0RE_1RF0LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_0LE0LE_1LF1LB_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_0RE0RE_1RF1RB_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_0LE0LE_1LF1LB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_0RE0RE_1RF1RB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_0LE0LE_1LF1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_0RE0RE_1RF1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_0LE0LE_1RD1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_0RE0RE_1LD1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16754_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RG0LE_1LF1LB_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LG0RE_1RF1RB_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
