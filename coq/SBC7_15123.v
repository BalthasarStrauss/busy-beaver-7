(* SBC7_15123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15123_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15123_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15123_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15123_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_0LE1LD_1RF1LC_0RA---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_0RE1RD_1LF1RC_0LA---_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15123_04 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_0LE1LD_1RF1LC_0RA---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_0RE1RD_1LF1RC_0LA---_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15123_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_1LE1RB_1LF0LE_0LA1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_1RE1LB_1RF0RE_0RA1RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15123_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD---_1LE0LA_0LF1LE_1RF1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15123_07 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD0LA_0LE---_0LF1LE_1RF1RA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15123_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD0RB_1RE0LA_0RF0LE_1LC1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15123_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD0RD_0LE1RA_1RF1LE_---1RG_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15123_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD0RD_1RE0LA_0RF0LE_1LC1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15123_11 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD1RA_1RE0LD_1LF0RF_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15123_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD0LA_1LA---_0LF1LE_1RF1RA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15123_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_0LF1LE_1RF1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15123_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LE0LA_0LF1LE_1RF1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
