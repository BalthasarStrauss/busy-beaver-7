(* SBC7_15260.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15260) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15260_00 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RE0LD_1RC1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15260_01 : ~halts (TM_from_str "1RB1LA_1LA0RC_---1RD_1RE0RC_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_---1LD_1LE0LC_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15260_02 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=100001 d1a=- *)
Lemma sbc7_15260_03 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RF0LD_0LE---_1RF1LF_1LG0RB_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0LF0RD_0RE---_1LF1RF_1RG0LB_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C A [0] [0] [0;0;1] [0] [1;1;0;0;0;1] [1;0;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15260_04 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15260_05 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LF1RD_0RE0LG_1LA0RG_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15260_06 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RE1LD_0LB0LF_1LF1RB_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LE1RD_0RB0RF_1RF1LB_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C D [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15260_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_0LE0RD_0LA1RC_1LG0RF_0RG---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15260_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RD0LD_1LE0LA_1RF0RE_---1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15260_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_1RE0LF_1LD0RG_0LA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15260_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1LC_1LC---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15260_11 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LC_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RC_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15260_12 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LC_0LF0RC_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RC_0RF0LC_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15260_13 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LE_0LF0RC_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RE_0RF0LC_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15260_14 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LE_0LF0RC_1LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RE_0RF0LC_1RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
