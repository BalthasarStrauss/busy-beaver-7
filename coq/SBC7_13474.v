(* SBC7_13474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RB_1RD1RA_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RB_1RD1RA_1RF0RG_0RA1LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RB_1RD1RA_1RF1RG_0RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RB_1RD1RA_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13474_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RD_0RE0LC_0RF0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13474_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_0RC0LG_0LF0RA_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LE_0LC0RG_0RF0LA_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13474_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RC1LD_1RD1LB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13474_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD---_1LB0LG_1LG0LF_0RA1RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD---_1RB0RG_1RG0RF_0LA1LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13474_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD---_1RE1LG_1LD0LF_0RA1RD_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD---_1LE1RG_1RD0RF_0LA1LD_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13474_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1LC_1RE1LA_0RG1RF_1RA0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13474_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1LC_1RE1LA_1RG1RF_1RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1RB_1RE---_0RF0LF_1LG0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13474_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1RB_1RE---_1RA0LF_1LG0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13474_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1RE_1LC1RG_0LB1LF_---1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13474_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE0LG_1LA0RG_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
