(* SBC7_13956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_00 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RD_1LA0RF_1LF1LG_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LD_1RA0LF_1RF1RG_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_01 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RD_1LA0RF_1LF1LG_0LA1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LD_1RA0LF_1RF1RG_0RA1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_02 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RG_1LA---_1LF0LB_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LG_1RA---_1RF0RB_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_03 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RG_1LA---_1LF0LB_0LA1LF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LG_1RA---_1RF0RB_0RA1RF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_04 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RG_1LA---_1LF1LB_0LA1LF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LG_1RA---_1RF1RB_0RA1RF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_05 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RG_1LA---_1LF1LD_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LG_1RA---_1RF1RD_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13956_06 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RG_1LA---_1LF1LD_0LA1LF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LG_1RA---_1RF1RD_0RA1RF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13956_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RA_0LA1RF_0RC1LD_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13956_08 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RA_0LA1RF_0RC1LD_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13956_09 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RE_0LA0RF_1RF0LB_0RD0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13956_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_0LA---_0RC1RD_0RG1RA_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13956_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_0LA0RE_0RC0RG_0RD0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13956_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD1RE_1LA0LA_0RD1RF_0RG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13956_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0LG_0LA0RE_0LF1LE_0RD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0RG_0RA0LE_0RF1RE_0LD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13956_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0LG_1RF0LA_0RD1LC_0LE0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0RG_1LF0RA_0LD1RC_0RE0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
