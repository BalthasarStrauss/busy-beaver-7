(* SBC7_19543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19543_00 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RF_0LA0LE_1RB1LD_1RG0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19543_01 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LE_1LA0RF_0RD1RA_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19543_02 : ~halts (TM_from_str "1RB1LC_1RC0LB_0RD0LE_1RE0RD_1LF0LG_1LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RB_0LD0RE_1LE0LD_1RF0RG_1RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19543_03 : ~halts (TM_from_str "1RB1LC_1RC0LC_0LD0RA_0RE0RD_1LF1LA_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_0RD0LA_0LE0LD_1RF1RA_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19543_04 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RF_0LB---_1LA0RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19543_05 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19543_06 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19543_07 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19543_08 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19543_09 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LE_1LE0LF_0LB1RD_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19543_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LF_1LE0LG_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19543_11 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0LD_0LB0RE_1RG1RF_1LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0RD_0RB0LE_1LG1LF_1RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19543_12 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RG_0LA1LE_0RF0LB_0LA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD0LG_0RA1RE_0LF0RB_0RA1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19543_13 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_0LA1LE_0LA0LB_---0RD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LF_0RA1RE_0RA0RB_---0LD_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19543_14 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_0LA1LE_0LA0LB_---0RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LF_0RA1RE_0RA0RB_---0LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.
