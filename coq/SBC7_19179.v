(* SBC7_19179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE0LF_1LB1RC_0RE1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_01 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LB1LF_0RF1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1RF_1LB1RC_0LF1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_04 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1RF_1LB1RC_0LG---_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_05 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RE1RD_0LD0LE_0RF1LB_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RF0LD_0RE0LD_1LB1RC_0RE1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_07 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RF0LD_0RE0LF_1LB1RC_0RE1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19179_08 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RF0LD_0RE0LG_1LB1RC_0RE1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19179_09 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_1LE---_1RE1LF_0LC0LE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19179_10 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE1LD_1RB0LE_1LF0RA_1LC0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE1RD_1LB0RE_1RF0LA_1RC0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19179_11 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0LD_1LE1LF_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0RD_1RE1RF_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19179_12 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF0RD_1RE0LC_0LF0RA_1LD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RF0LD_1LE0RC_0RF0LA_1RD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19179_13 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF0RD_1RE0LC_0LF0RA_1LD1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RF0LD_1LE0RC_0RF0LA_1RD1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19179_14 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF1RD_1LE0RF_1RA0LB_0LD---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
