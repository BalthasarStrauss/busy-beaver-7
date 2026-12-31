(* SBC7_14034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14034_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_0RE0RG_1LA0LG_1RE---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14034_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_0RE1RB_1LA0LG_1RE---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14034_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_0RE1RB_1LA0LG_1RE---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_14034_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LD_0RA1RF_1LB1RG_1RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14034_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1RD_0RA1LD_0LB---_0RA1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14034_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_1RE0LA_0RF1LG_0LA1RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14034_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_1RE0LA_1RF1LB_1LC0LB_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14034_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1LD_1RA1LA_0RG1RF_0RF1RD_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14034_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1LD_1RA1LA_1RG1RF_0RF1RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14034_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA0RD_1RE0LD_0RF1LC_1LC1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14034_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RD_1RF0LA_0RB1RE_1RB---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14034_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RD_1RF0LA_0RB1RE_1RB---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14034_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RD_1RF0LA_0RB1RE_1RB---_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14034_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0LD_0LE---_1RF1LB_0RB1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0RD_0RE---_1LF1RB_0LB1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14034_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0RD_0LA0RB_1LF---_1RC0LD_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0LD_0RA0LB_1RF---_1LC0RD_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
