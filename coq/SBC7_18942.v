(* SBC7_18942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_00 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD0LD_0RE0RF_1LB1RC_0LE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18942_01 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD0LD_1RE1LB_1LA0LB_1RC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_02 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD0LD_1RE1LB_1LA0LB_1RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE0LB_1LB1RC_1RG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_04 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LB1RC_---0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_05 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LB1RC_1LB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18942_06 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LF1RC_0LC0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18942_07 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RE0LB_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18942_08 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RE0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_18942_09 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RG1LD_1RA0LE_0LA1LA_1LF1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LG1RD_1LA0RE_0RA1RA_1RF1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A A [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18942_10 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LA0RD_1LE---_0LF1RA_0RG1LB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18942_11 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LA1RC_1LE---_0LF1RA_0RG1LB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18942_12 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LA1RC_1LE---_0RF1LB_1RG1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18942_13 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_1RE1LD_0RF0LE_1LE1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18942_14 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_1RE1LD_0RF0LE_1LG1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.
