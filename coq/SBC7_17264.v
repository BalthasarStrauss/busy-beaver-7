(* SBC7_17264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_01 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_02 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_03 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD1RA_1RE0LD_1LF0RF_0RB0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_04 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD1RB_0RE0LF_1LF0RA_0LA---_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_0RD1LB_0LE0RF_1RF0LA_0RA---_0RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_05 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD1RF_1LE0LA_1RC0LA_0RG---_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD---_1LE0RF_1LA1RF_0RA0LC_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_07 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD---_1LE0RF_1LA1RF_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17264_08 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD0RA_1LA---_1RF1LE_1RA1LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17264_09 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1LE0RA_1LC1LF_0LD---_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1RE0LA_1RC1RF_0RD---_1RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17264_10 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1LE0RA_1LC1LF_0LD0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1RE0LA_1RC1RF_0RD0RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17264_11 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1LE0RA_1LC1LF_0LD0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1RE0LA_1RC1RF_0RD0RF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17264_12 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RA_0LE---_1RF1LE_1RA1LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17264_13 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD---_1LE1RF_1LA0RC_0RE1RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17264_14 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
