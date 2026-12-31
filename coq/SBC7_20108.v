(* SBC7_20108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20108_00 : ~halts (TM_from_str "1RB1RC_1LC---_0LF0RD_1RG0RE_1LC1RG_0LD0RE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20108_01 : ~halts (TM_from_str "1RB1RC_1LC---_0LF0RD_1RG1RE_0LA0LC_0LD0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1111 d1a=- *)
Lemma sbc7_20108_02 : ~halts (TM_from_str "1RB1RC_1LC---_0RD1LD_1LE1RG_0LF0LC_1RC0LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LD1RD_1RE1LG_0RF0RC_1LC0RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20108_03 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0RD_0LE0RC_1LF1RG_0LG1LA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20108_04 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0RD_1RG1LE_1RD0LF_1LD1RC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20108_05 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1LE1LG_0RA1LG_1RE1RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LF0RD_1RE1RG_0LA1RG_1LE1LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20108_06 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RD0LE_0RA1LF_0LG0RE_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20108_07 : ~halts (TM_from_str "1RB1RC_1LC---_0RG1LD_0LE1RF_1LF0LD_1LG0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LG1RD_0RE1LF_1RF0RD_1RG0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20108_08 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1RD_1RB1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1LD_1LB1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20108_09 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1RD_1RG1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1LD_1LG1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20108_10 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1LE1RD_0RA1LF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1RE1LD_0LA1RF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20108_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0RD1LE_0LF0RG_1LC1RB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20108_12 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0RD1LE_0LF0RG_1LC1RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20108_13 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0RE1LE_0LF0RG_1LC1RB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20108_14 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0RE1LE_0LF0RG_1LC1RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
