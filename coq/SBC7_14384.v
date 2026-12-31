(* SBC7_14384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14384_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA0LD_1RE0LE_0RF1LC_0LB0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RA0RD_1LE0RE_0LF1RC_0RB0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14384_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1LD_1RE1RF_0LD1RE_0RB---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14384_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1LD_1RE1RF_0LD1RE_0RB---_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14384_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1LD_1RE1RF_0LD1RE_0RB---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14384_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1LD_1RE1RF_0LD1RE_0RB---_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14384_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RB_1LE1RA_0LF---_0RB0RF_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14384_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RD_0RF0LE_---1RD_0LG1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14384_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RD_0RF0LE_---1RD_1LC1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14384_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RD_0RF0LE_---1RD_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=00 d1a=01 *)
Lemma sbc7_14384_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1LA_0RF0RE_1RD---_1RA1RG_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [0] [0] [1;0] [0;0] [1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14384_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LD0LD_1LE1RF_1LA0LB_1LB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RD0RD_1RE1LF_1RA0RB_1RB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14384_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LD1LD_1RE1RF_0RB0RC_0LA---_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14384_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RD_1RF0LB_1LA0LA_0RB0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14384_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LD_0LE1RF_1RF1LB_0RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RD_0RE1LF_1LF1RB_0LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14384_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LD_0LE1RF_1RF1LB_0RB1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RD_0RE1LF_1LF1RB_0LB1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
