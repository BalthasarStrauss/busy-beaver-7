(* SBC7_12988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12988_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_1LB1LC_0RD0LF_1LG0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LE1RD_1RB1RC_0LD0RF_1RG0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12988_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12988_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LA1RD_1RE1RC_0RF1RG_1LC---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12988_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RF1LD_1RE1LA_1LG0LD_0RE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_0LF1RD_1LE1RA_1RG0RD_0LE---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12988_04 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RG1LD_0RD0LE_1LA---_1LC0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_0LG1RD_0LD0RE_1RA---_1RC0LF_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12988_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RB1LD_1LE1RE_1LA1LB_---1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LB1RD_1RE1LE_1RA1RB_---1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12988_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE0LD_1RC---_1LF1LB_1LA0RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE0RD_1LC---_1RF1RB_1RA0LG_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12988_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12988_08 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF1LD_1LE1RE_0RA1LB_0LD---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF1RD_1RE1LE_0LA1RB_0RD---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12988_09 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF1LD_1LE0RB_0LC1RG_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LF1RD_1RE0LB_0RC1LG_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12988_10 : ~halts (TM_from_str "1RB0LB_0LC1RE_---1RD_1LD0LE_0RF1LF_0LG0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12988_11 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_0LF1LA_1LC0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_0RF1RA_1RC0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12988_12 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RE1LD_1LE1RF_0RA1LF_0LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LE1RD_1RE1LF_0LA1RF_0RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12988_13 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0LA_0LC1LE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0RA_0RC1RE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12988_14 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG0LD_0RE---_0LF0RF_1LA0RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG0RD_0LE---_0RF0LF_1RA0LG_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
