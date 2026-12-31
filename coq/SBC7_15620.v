(* SBC7_15620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_00 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1LE0LB_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1RE0RB_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_15620_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LG_1LE0LF_---0RF_1RA1RF_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB0RG_1RE0RF_---0LF_1LA1LF_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15620_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD---_1RE0LF_0RF1LG_1RB0LE_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15620_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RB0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15620_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RD0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_15620_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---0RE_0RA0RF_1RA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---0LE_0LA0LF_1LA0LG_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_15620_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD---_1LE1LD_0LF1LG_1LB0RA_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD---_1RE1RD_0RF1RG_1RB0LA_1LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LB_0RB0RG_0RF0RB_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_0RB0RG_1RA0LF_---1RD_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_0RB0RG_1RA0RB_---1RD_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_15620_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_0RG1LB_---0RF_1LA0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_0LG1RB_---0LF_1RA0LG_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15620_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1LA0LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_15620_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1RG_1RA0LB_0RF---_1RC1RF_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB0RA_0RF0RB_1RG0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15620_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB0RA_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
