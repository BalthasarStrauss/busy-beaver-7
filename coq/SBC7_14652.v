(* SBC7_14652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14652_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_0RD0LE_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_0LD0RE_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14652_01 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0RD_1RC0LE_0RC0LG_1LG1RA_1RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_02 : ~halts (TM_from_str "1RB0RC_1LC---_1RG0LD_0LE1RF_1RF0LB_0LA1LC_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LG0RD_0RE1LF_1LF0RB_0RA1RC_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14652_03 : ~halts (TM_from_str "1RB0RC_1LC---_1RG0LD_0RE1LF_1LF1RC_0LC1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_04 : ~halts (TM_from_str "1RB0RC_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_05 : ~halts (TM_from_str "1RB0RC_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_06 : ~halts (TM_from_str "1RB0RC_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_07 : ~halts (TM_from_str "1RB0RC_1LC0LA_0RE0LD_1RE0LE_0RF1RG_0LA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14652_08 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RD0LD_1RE0LE_1RB0LF_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14652_09 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RF0LD_1LE0LG_0LB0LB_1RA1RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1LF0RD_1RE0RG_0RB0RB_1LA1LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14652_10 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RF0LD_1LE0LG_0LB0LF_1RA1RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1LF0RD_1RE0RG_0RB0RF_1LA1LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14652_11 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LD1RA_1LE0RA_1LF0LC_0LA0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14652_12 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RA1LD_0LE0LB_1LF0RC_0RF0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LA1RD_0RE0RB_1RF0LC_0LF0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14652_13 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RA1LD_0LE0LB_1LF0RG_0RF0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LA1RD_0RE0RB_1RF0LG_0LF0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14652_14 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0LD_1LB1LF_1LB0RD_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE0RD_1RB1RF_1RB0LD_0LG---_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
