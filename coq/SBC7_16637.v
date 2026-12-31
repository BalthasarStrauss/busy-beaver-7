(* SBC7_16637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_00 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_01 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD0RD_0LE0RF_1RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1RD0LD_0RE0LF_1LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_02 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD1RE_0LE---_0RG0LF_0RC1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_03 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16637_04 : ~halts (TM_from_str "1RB1RB_1LB0RC_---0RD_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16637_05 : ~halts (TM_from_str "1RB1RB_1LB0RC_1RD1LD_1LE1LA_0RF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0LC_1LD1RD_1RE1RA_0LF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16637_06 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD0LE_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16637_07 : ~halts (TM_from_str "1RB1RB_1LC---_1LE0RD_0RF0LB_1RE0RF_1RA1RG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16637_08 : ~halts (TM_from_str "1RB1RB_1LC---_1RG0LD_0LE0RC_1RF0LB_0LD0LA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1LG0RD_0RE0LC_1LF0RB_0RD0RA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_09 : ~halts (TM_from_str "1RB1RB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_10 : ~halts (TM_from_str "1RB1RB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_11 : ~halts (TM_from_str "1RB1RB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_12 : ~halts (TM_from_str "1RB1RB_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE1RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_16637_13 : ~halts (TM_from_str "1RB1RB_1LC0LC_1RF0LD_1LE0RC_1LC0LG_1RA0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RC_1LF0RD_1RE0LC_1RC0RG_1LA0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16637_14 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RF_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
