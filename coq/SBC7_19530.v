(* SBC7_19530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19530_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA0LD_1RA0LF_1RA---_1LD0LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LA0RD_1LA0RF_1LA---_1RD0RG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19530_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA0LD_1RA0LF_1RA---_1LD0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LA0RD_1LA0RF_1LA---_1RD0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA0LD_1RE0LA_0RF1LG_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA0LD_1RE0LA_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19530_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RE_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19530_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RE_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RE_1RF0LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_1LA---_1RF0LG_1RG0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_1LA1LG_1RB0LF_0RD0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LE0RD_1RA1RG_1LB0RF_0LD0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF0LD_1LA---_1RB1LF_0LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF0RD_1RA---_1LB1RF_0RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF0LD_1LA---_1RB1LG_0LB0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF0RD_1RA---_1LB1RG_0RB0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19530_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0LD_0RE0LA_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19530_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE0RA_1LA0LG_1RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE0LA_1RA0RG_1LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19530_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE1LG_1LA0LD_1RC1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE1RG_1RA0RD_1LC1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
