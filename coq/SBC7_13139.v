(* SBC7_13139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13139_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_1RD0RB_1LD1LG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_1LD0LB_1RD1RG_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13139_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE1LF_0LA0RB_1LE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE1RF_0RA0LB_1RE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13139_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LE_1LD1LE_0LF0LG_1LA0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RE_1RD1RE_0RF0RG_1RA0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13139_03 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RC_1LE0RF_1RF1LC_1RG0RA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LC_1RE0LF_1LF1RC_1LG0LA_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_13139_04 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0LA_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13139_05 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_0LE1RF_0RF1LC_0LA1LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_0RE1LF_0LF1RC_0RA1RB_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13139_06 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RE_1RC1LG_1RF1RB_1LG0RB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13139_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0LG_1RA1LF_0LD0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0RG_1LA1RF_0RD0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13139_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13139_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13139_10 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RG_1LE0RE_1LB0LF_1LE0LA_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13139_11 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RG_1RE0LG_0RF0RA_1LC1RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13139_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_1LE1LE_1RC0LC_0RG0RA_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13139_13 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LD_1RE0LG_1RF1LC_0RG0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13139_14 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RB_1LB1RA_1LE0LF_1RC0LG_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
