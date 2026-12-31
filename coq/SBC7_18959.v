(* SBC7_18959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1RA_0RE0RC_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1RD_0RF1LE_1RF1LC_0LC1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_02 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0LE0RG_1LC1RF_1RG0LA_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0LE1RF_0RB0LE_1RG0LE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_04 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0LE1RF_0RB0RA_1RG0LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0RE0RG_1LC1RF_1RD0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0RE0RG_1LC1RF_1RD0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0RE1RB_1LC1RF_1RG0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_08 : ~halts (TM_from_str "1RB0RD_1LC---_0RD0RA_1LE1RF_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18959_09 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1LD_1LE1RG_1LF0LC_1RA0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RF1RD_1RE1LG_1RF0RC_1LA0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_10 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_11 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0RA_1LE1RF_0LF0LF_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_12 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0RA_1LE1RG_0RF0LG_0RD0LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18959_13 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0RA_0LC1RF_1LE0LF_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18959_14 : ~halts (TM_from_str "1RB0RD_1LC0LA_0RE1LA_0LE1RC_1LF1RG_0LB---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
