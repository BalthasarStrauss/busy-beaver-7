(* SBC7_14185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_00 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RA_0RB0RG_0LF0RD_1RB0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14185_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RA_0RB1RB_0LA0RG_0LD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14185_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_1LB1RA_0LF0LG_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LF_1RB1LA_0RF0RG_0LA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14185_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_1RB1RA_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LG_1LB1RF_1RA---_0LG1LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RG_1RB1LF_1LA---_0RG1RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_05 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RA_0LB1LB_0LA0RG_0RC1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_14185_06 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RD_1LB1RA_0LA0RE_1LG1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14185_07 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD0LA_1LE1RE_1LA0RG_1LE1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD0RA_1RE1LE_1RA0LG_1RE1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14185_08 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD1LE_1LB0RF_1LA---_0LC0RG_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD1RE_1RB0LF_1RA---_0RC0LG_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_09 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LB0RD_0RE0RE_1RC0LC_1LA1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_10 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RC_0RE1LG_1RC1LA_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LC_0LE1RG_1LC1RA_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14185_11 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RD_0LE1RB_1RB1LC_0LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LD_0RE1LB_1LB1RC_0RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14185_12 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RF_0RE---_0RB1LF_1RG1RD_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD1RA_1RE0LD_1LA0RB_1RB1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14185_14 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD1RA_1RE0RB_1LE0LA_1RE0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
