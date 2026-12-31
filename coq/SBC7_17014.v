(* SBC7_17014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_00 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RG_1LA0RB_1RF0LE_0LB---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_01 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LB_1RE0RG_1LF0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_02 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1LG_0RF0LE_1LC0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1LG_0RF0LE_1LC0RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_04 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1LG_0RF0LE_1LC0RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_05 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1RE_0RF0LE_1LC0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1RE_0RF0LE_1LC0RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17014_07 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1RE_0RF0LE_1LC0RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17014_08 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA---_1RE1RE_0RF0LE_1LC0RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_09 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0LG_0LB0LF_0LC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0RG_0RB0RF_0RC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_10 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0LG_1LA0LF_0LC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0RG_1RA0RF_0RC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_11 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0LG_1LA0LF_0LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0RG_1RA0RF_0RE1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_12 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0RC_1LA0LF_0LG1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0LC_1RA0RF_0RG1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17014_13 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC1RF_0RD0LE_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17014_14 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC0RA_0LF0LE_0RD0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
