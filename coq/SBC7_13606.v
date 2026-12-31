(* SBC7_13606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13606_00 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LE1RD_1LB1RE_1RF1RD_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13606_01 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0LA_1LB1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0RA_1RB1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13606_02 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0LG_1LB1LA_1LA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0RG_1RB1RA_1RA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13606_03 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0LG_1LB1LA_1LA0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0RG_1RB1RA_1RA0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13606_04 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0LG_1LB1LG_1LA0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0RG_1RB1RG_1RA0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0RE_1LB1LA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0LE_1RB1RA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_06 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE0RF_1LB1LA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE0LF_1RB1RA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_07 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1LC_1LB1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1RC_1RB1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_08 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1LC_1LB1LA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1RC_1RB1RA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13606_09 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1LG_1LB1LA_1LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1RG_1RB1RA_1RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_10 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1LG_1LB1LA_1LA0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1RG_1RB1RA_1RA0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_11 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1LG_1LB1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1RG_1RB1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_12 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1RE_1LB1LA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1LE_1RB1RA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13606_13 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_1RE0LG_1LF1LD_1LA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_1LE0RG_1RF1RD_1RA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13606_14 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RD1LB_0LE0RF_0RA1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
