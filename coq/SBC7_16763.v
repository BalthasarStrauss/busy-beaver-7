(* SBC7_16763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_00 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LF0RD_0LE1RB_0RF0LG_1LG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RF0LD_0RE1LB_0LF0RG_1RG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_01 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LG0RD_1LE1RB_0LF---_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_0RG0LD_1RE1LB_0RF---_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_02 : ~halts (TM_from_str "1RB1RC_1LA1LC_0RG0LD_1RE1LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_03 : ~halts (TM_from_str "1RB1RC_1LA1LC_0RG0LD_1RF0LE_0RB0LB_0RA---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16763_04 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LD0LB_1RE0RB_0RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16763_05 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LD0LB_1RE0RB_1RG1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16763_06 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LD0LB_1RE0RB_1RG1RF_0RD0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16763_07 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LE1RD_0RC1LF_0LB1RF_---0LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_1RE1LD_0LC1RF_0RB1LF_---0RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16763_08 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LF0RD_0LE1RB_0RC0LF_0LG---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_1RF0LD_0RE1LB_0LC0RF_0RG---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16763_09 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LF0RD_0RE0LC_0LC0RG_1RE1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16763_10 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LF0RD_0RE0LD_0LC0RG_1RE1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_11 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LF0RD_1LE0LG_0LB---_1LD1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_1RF0LD_1RE0RG_0RB---_1RD1LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16763_12 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RE0LD_0LF0RC_1LF1RB_0RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RC_1LE0RD_0RF0LC_1RF1LB_0LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_13 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF0LD_0RE1LA_0LC0RF_0RG---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16763_14 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RG0LD_1RF0RE_0LB0RF_0RA---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
