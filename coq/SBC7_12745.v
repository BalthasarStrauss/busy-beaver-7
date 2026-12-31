(* SBC7_12745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0RD_0RC1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0LF_1RD---_0RG0RF_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12745_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RA_1RB0LE_1LF1LG_0RE1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD0LA_1LB0RE_1RF1RG_0LE1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12745_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_1RD1RG_1LE1LE_0RC0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---1LB_0RG0RD_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LF_0RF---_1LA0RB_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12745_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF1LA_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat F B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_07 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RF_0RE1LG_0LA1RC_0LE0RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_08 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE---_0LA1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_09 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RC_1RD0RF_0RG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_10 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RC_1RD1LF_0RD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_11 : ~halts (TM_from_str "1RB0LA_1LB1RC_1RB0RD_1LE1RF_1LA0RC_1RG0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12745_12 : ~halts (TM_from_str "1RB0LA_1LC---_0LD1LD_1RE0RG_1RF0RC_0RG0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_13 : ~halts (TM_from_str "1RB0LA_1LC---_0RE0LD_1RE0RB_0RF0LG_0LA1RD_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12745_14 : ~halts (TM_from_str "1RB0LA_1LC---_1RA0RD_0RG1LE_0LF0RC_1RD0RB_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
