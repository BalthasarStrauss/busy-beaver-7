(* SBC7_14268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14268_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14268_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14268_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA0LB_0LF1LD_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA0RB_0RF1RD_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14268_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA0LB_0LF1LD_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA0RB_0RF1RD_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14268_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG1LD_0RB---_0LG1LA_1LE1LF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG1RD_0LB---_0RG1RA_1RE1RF_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14268_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1LG_1LA1LB_0RA1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_---1RD_0RE1RG_1RA1RB_0LA1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14268_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0RD_1RE0LD_0RB0LB_1RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14268_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE0RD_---0RB_1RA1LE_0RB1RG_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14268_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LF0RD_0RB1LE_1RA0RC_1RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14268_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RF0LD_1LE0RC_1LA1LD_0LB1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14268_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14268_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LE1LD_0LC1LG_1RB---_0RA1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RE1RD_0RC1RG_1LB---_0LA1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14268_12 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LD_0LE1LA_1LA0RA_0LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RD_0RE1RA_1RA0LA_0RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14268_13 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE0RD_0RG0LB_---1LA_1RG1RB_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14268_14 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB0LG_1LD0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
