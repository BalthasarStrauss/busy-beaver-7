(* SBC7_15384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15384_00 : ~halts (TM_from_str "1RB1LC_0LA0RA_0RD---_0LG0RE_1LF1RG_0LD1RB_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15384_01 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RD_0RE0RG_1LF---_1LA0LA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LC_0RD1LD_0LE0LG_1RF---_1RA0RA_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15384_02 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RE_1LE1LB_1RB0RF_1LC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15384_03 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RG_1LE1LB_0LF0LB_0RA---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LC_1RD1LG_1RE1RB_0RF0RB_0LA---_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15384_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB1LF_1RE1LE_1RA0RC_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RD0LD_1LG1RE_0RF1LF_1LA0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RD1RG_1LG1RE_0RF0LC_1LA0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LF1RE_0RC0LG_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15384_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LG_1RE0LA_1RF0RB_1RC---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD0RG_1LE0RA_1LF0LB_1LC---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1RE0RF_1RC0RG_1LB---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15384_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1RE0RF_1RC0RG_1LB---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15384_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_0RE1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_0LE1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15384_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0RG_1RE---_1LF0RF_0RB0LC_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15384_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LF_0RE0LG_1LB1RB_1RD0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB1RF_0LE0RG_1RB1LB_1LD0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
