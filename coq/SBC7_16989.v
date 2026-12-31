(* SBC7_16989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RB1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LB1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RG_0LF---_1RD1LC_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LG_0RF---_1LD1RC_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RE_0LA---_0LF0RD_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LE_0RA---_0RF0LD_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16989_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RE_0LA---_0LF0RD_1RB1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LE_0RA---_0RF0LD_1LB1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RE_1RD0LA_0RF1RG_1LG1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16989_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RF_0LA1RB_1LD1LF_1LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LF_0RA1LB_1RD1RF_1RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RG_0LA1RB_0LF0LG_---1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LG_0RA1LB_0RF0RG_---1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16989_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_0RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_0LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA0RB_0LF0RG_0LA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA0LB_0RF0LG_0RA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA0RB_1LD0RF_1RG---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA0RB_1LD0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA0RG_0LF0RA_0LD1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA0LG_0RF0LA_0RD1RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16989_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA1LF_0LD0RA_1LG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA1RF_0RD0LA_1RG---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
