(* SBC7_13485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13485_00 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA0LD_0RE0RG_1RF0RA_1LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13485_01 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13485_02 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LA0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13485_03 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD---_0LE0RB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13485_04 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1LD_1LE0LA_0RF1LG_1LB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1RD_1RE0RA_0LF1RG_1RB0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13485_05 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1RE_1LA0LG_0LF0RE_0RA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1LE_1RA0RG_0RF0LE_0LA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13485_06 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1RE_1LA0LG_1LE0RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1LE_1RA0RG_1RE0LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13485_07 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1RE_1LE0LG_1LB0RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1LE_1RE0RG_1RB0LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13485_08 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1RF_1LE0LG_1LB0RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1LF_1RE0RG_1RB0LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13485_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0RE_0RG1LE_1RF---_1LF0RD_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13485_10 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_0RE1LF_1LB0RD_1RE1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_0LE1RF_1RB0LD_1LE1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13485_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13485_12 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD---_1LB1LE_1RD0RF_1RA1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RD---_1RB1RE_1LD0LF_1LA1LG_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13485_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LD1LC_1RE1RF_0RA---_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13485_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RB---_0RF0LE_1RD0LB_0RG0RD_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_0LB---_0LF0RE_1LD0RB_0LG0LD_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
