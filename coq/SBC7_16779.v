(* SBC7_16779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD0LC_1LE1RF_1LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_01 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_04 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16779_05 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LD0RB_0RE0LF_1RC0RE_0LG0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16779_06 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LD0RB_0RE0LF_1RC1RF_0LG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16779_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LE1RB_1RC1LF_1LD0LE_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1RE1LB_1LC1RF_1RD0RE_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16779_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RE0LD_0LC1LE_0LF---_1RA0LG_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1LE0RD_0RC1RE_0RF---_1LA0RG_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16779_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RE0LD_0RE1LG_0LB0RF_1RA---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [0;0;1;1;0] [1;0;1;1;0] [0;0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16779_10 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RF0LD_1RA0LE_1LC1LD_1RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_---0LD_0RE0LD_1LF1RG_1LA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_16779_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1LD_1LA0LE_1LG1RF_0LF0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_---1RD_1RA0RE_1RG1LF_0RF0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16779_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LG0LD_1LE1LB_0RF0LD_1RA1LF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16779_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RB0LD_1LA0LG_1RF---_1RG0RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
