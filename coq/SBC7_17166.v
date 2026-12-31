(* SBC7_17166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17166_00 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RC_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17166_01 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RC_0RD0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17166_02 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RF_0RD0LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17166_03 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RF_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17166_04 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RF_0RD0LF_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17166_05 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RF_0RD0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17166_06 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1LE0RG_1LA1RF_0RD0LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17166_07 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD0RG_1LA0RF_1LD1RC_0RE0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17166_08 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD0RG_1LA0RF_1LD1RC_0RE0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17166_09 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1LE_1LA0RF_1LF0LB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_0LD1RE_1RA0LF_1RF0RB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17166_10 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1LE_1LA0RF_1LF0RD_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_0LD1RE_1RA0LF_1RF0LD_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17166_11 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RF_1LA0RG_1LD1RC_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17166_12 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RG_1LA0RF_1LD1RC_0RE0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17166_13 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RG_1LA0RF_1LD1RC_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17166_14 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RG_1LA0RF_1LD1RC_0RE0LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
