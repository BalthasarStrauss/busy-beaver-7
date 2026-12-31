(* SBC7_17018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17018_00 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0LE_0LF1LB_1LG1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RB_1RG1RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17018_01 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0LE_0LF1LG_1LB1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RG_1RB1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17018_02 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0LG_0LF0RE_1LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0RG_0RF0LE_1RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17018_03 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0LG_0LF1LB_1LA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0RG_0RF1RB_1RA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17018_04 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0LG_0LF1LB_1LA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0RG_0RF1RB_1RA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17018_05 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA1LF_0RD1LG_0LG---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA1RF_0LD1RG_0RG---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_06 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RF_0LA---_0LE0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RF_0LA0RB_0LE1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_08 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RF_0LA1LF_0LE1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_09 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17018_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_12 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17018_14 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB0LB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
