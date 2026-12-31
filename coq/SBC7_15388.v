(* SBC7_15388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15388_00 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0LG_0RE---_1RF0LG_1RA1RD_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15388_01 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LE_1LA0RE_0RF1RG_1LG1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15388_02 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD1RE_0RG0LE_1LA0RD_1RE---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_15388_03 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LC_0RE1LB_1RG1RB_0RE0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0RC_0LE1RB_1LG1LB_0LE0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15388_04 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LG_0RE---_0RC1RF_1RA1RE_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15388_05 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LG_1RE---_0RC1RF_1RA1RE_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15388_06 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RA_0RE0LC_1RA0LE_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15388_07 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LG_1RA1LE_0RC1RF_---1RE_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15388_08 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LF_0RE0LB_1LF1LG_0LG---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RF_0LE0RB_1RF1RG_0RG---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15388_09 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LF_0RE0LB_1LF1RD_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RF_0LE0RB_1RF1LD_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15388_10 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LF_0RE0LB_1LF1RD_0LG---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RF_0LE0RB_1RF1LD_0RG---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15388_11 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD---_1LE0RE_1RF0LG_1LF1LG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0LD---_1RE0LE_1LF0RG_1RF1RG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15388_12 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD0LF_1RA1RE_1RF0LC_1LE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15388_13 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD0RB_1LF1RE_1RC0LG_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15388_14 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD1RC_1LE1RA_0LF---_0RB1LF_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
