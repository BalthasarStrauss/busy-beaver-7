(* SBC7_19897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19897_00 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RA0LD_1LE1RC_0RD0LG_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_0LA0RD_1RE1LC_0LD0RG_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19897_01 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RC1LA_0RA1RE_1LB0RD_1LG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_0LC1RA_0LA1LE_1RB0LD_1RG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19897_02 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RB1LA_0RA1RE_1LB0RD_1LG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_1LB1RA_0LA1LE_1RB0LD_1RG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19897_03 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE1LA_0RA1RE_1LA0RD_1LG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_1LE1RA_0LA1LE_1RA0LD_1RG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19897_04 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE1LA_0RA1RE_1LB0RD_1LG---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_1LE1RA_0LA1LE_1RB0LD_1RG---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19897_05 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_0RE0LB_1LF---_1RG0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_0LE0RB_1RF---_1LG0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19897_06 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RE0LB_1LF---_1RG0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LE0RB_1RF---_1LG0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19897_07 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LE1RD_0RG0RB_1RA1LC_---0RC_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19897_08 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LE1RD_0RG0RB_1RA1LC_---0RC_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19897_09 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LE1RD_0RG0RB_1RA1LC_---0RC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19897_10 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RA1LD_0LE0RC_1LB0LE_0LD1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RG_1LA1RD_0RE0LC_1RB0RE_0RD1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19897_11 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RA1LD_0LE0RC_1LB0RF_0LD1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RG_1LA1RD_0RE0LC_1RB0LF_0RD1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19897_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RB0LD_1LE1LG_1LB0LC_0LE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LB0RD_1RE1RG_1RB0RC_0RE0LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19897_13 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RF0LD_1LE1LG_1LB0LC_0LE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LF0RD_1RE1RG_1RB0RC_0RE0LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A G C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19897_14 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD0RD_1RE0RB_1LA1LD_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RD0LD_1LE0LB_1RA1RD_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
