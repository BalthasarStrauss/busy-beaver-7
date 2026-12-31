(* SBC7_15252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15252_00 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD0RF_1LE0RB_0LA1RD_1RG0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_01 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD0RG_0LA0LF_---1RC_1LC0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD0LG_0RA0RF_---1LC_1RC0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_02 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD1RG_0LA0RE_0RC0RF_0LE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_03 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD1RG_0LA0RE_0RC0RF_1LD---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15252_04 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RC_1LB0RG_0LF0RE_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15252_05 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RC_1LB0RG_0LF1RB_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_06 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD1LA_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RF_1RD1RA_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_07 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RF_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_08 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD1RE_0LE0RA_0RG1RC_---1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_15252_09 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0RC_1RE1RG_1LA---_0LA1LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0LC_1LE1LG_1RA---_0RA1RG_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15252_10 : ~halts (TM_from_str "1RB1LA_0RC0LG_0RD0RB_1LE0RA_1LF---_1RF1LB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_11 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RD_0LE1RA_1LA1LF_0LB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LD_0RE1LA_1RA1RF_0RB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15252_12 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RF_0LE0RA_1RB1LC_0LE1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LF_0RE0LA_1LB1RC_0RE1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15252_13 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1LC_0LE0RG_1LF1LB_0LA---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1RC_0RE0LG_1RF1RB_0RA---_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15252_14 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1LF_0LE0RB_1RB1LC_0RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1RF_0RE0LB_1LB1RC_0LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
