(* SBC7_16669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_16669_00 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LB_1LE1RF_0LF---_1RG0LC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_01 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_02 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_03 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_04 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LF_1LA0RG_1LD1RC_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_05 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0LG_1LA0RG_1LF1RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16669_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RA_0LF1RG_0RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16669_07 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RA_0LF1RG_0RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16669_08 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RA_0LF1RG_1RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16669_09 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RA_0LF1RG_1RC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16669_10 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA0LD_0LG1LE_1LF0RF_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RA0RD_0RG1RE_1RF0LF_1RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16669_11 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA0LD_0LG1LE_1LF0RF_1LA0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RA0RD_0RG1RE_1RF0LF_1RA0LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16669_12 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA0RD_0RE1RF_1LF1RG_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16669_13 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA0RD_1LA1LF_1LD0RC_0LG---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RA0LD_1RA1RF_1RD0LC_0RG---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16669_14 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_0RE0LC_1RF0LF_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
