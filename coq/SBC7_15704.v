(* SBC7_15704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_00 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0RD_0LE1LB_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15704_01 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1LE_0LA0RG_0RF---_1LB1RA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_02 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1LG_0LE0RD_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RD1RG_0RE0LD_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_03 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LG_0RC---_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_04 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF1RF_0LG---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_05 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF1RG_0RC0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_06 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_1RF0LG_0LG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15704_07 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_0RF1LE_0RC0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15704_08 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_0RF1LE_0RC1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_09 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_1RE0RG_---1LF_1RF0LA_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_10 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RE_0LA1LB_0RF1RG_0LA0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15704_11 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RE_0LA1RG_0RF---_1RG0RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15704_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD---_1LE0RG_0LF0LF_0LA1LA_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD---_1RE0LG_0RF0RF_0RA1RA_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15704_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LD1LB_---1RF_1LG0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RD1RB_---1LF_1RG0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15704_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LD1LB_---1RF_1LG0LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RD1RB_---1LF_1RG0RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
