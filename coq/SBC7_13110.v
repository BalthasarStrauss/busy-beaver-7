(* SBC7_13110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13110_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE1RE_0RA1LB_0LA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE1LE_0LA1RB_0RA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1RD_1LE0RD_1RF0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_13110_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE1RD_1RC0RC_1LF1RA_0LA1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13110_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13110_04 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE1LD_0LE0RF_0RF1RG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE1RD_0RE0LF_0LF1LG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_05 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13110_06 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LB0RB_0RD0LA_1RF0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RB0LB_0LD0RA_1LF0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13110_07 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13110_08 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF1LD_1LE0RB_0LC1RG_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LF1RD_1RE0LB_0RC1LG_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13110_09 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RG0RD_0RE---_1LF1RA_1LC0RC_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13110_10 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LG1LD_1LA0RE_0LA1RF_0RB---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RG1RD_1RA0LE_0RA1LF_0LB---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_11 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RF0LD_1LA---_0LF1LA_1RG0RF_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LF0RD_1RA---_0RF1RA_1LG0LF_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_12 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_0LF0LD_1LE0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_0RF0RD_1RE0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_13 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LG0LD_1LA---_1LF1LA_0LD0RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1RG0RD_1RA---_1RF1RA_0RD0LG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13110_14 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA0RE_1LF1LA_0LG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA0LE_1RF1RA_0RG0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
