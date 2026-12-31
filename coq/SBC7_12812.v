(* SBC7_12812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12812_00 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LE0RG_0RA1LG_---1RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RE0LG_0LA1RG_---1LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_01 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RE1LD_1LB0RB_0LF0LA_0RD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LE1RD_1RB0LB_0RF0RA_0LD1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_02 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF1LD_1LE0RG_0LC1RA_0RD---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF1RD_1RE0LG_0RC1LA_0LD---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12812_03 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF1LG_1LC0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF1RG_1RC0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_1RF0RE_1LC1RG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_1LF0LE_1RC1LG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12812_05 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LE---_1RF0LB_1LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RE---_1LF0RB_1RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12812_06 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LD0RD_1RE0LF_1LA0RA_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RD0LD_1LE0RF_1RA0LA_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12812_07 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_08 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE1LG_0LC1RF_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LF1RD_1RE1RG_0RC1LF_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12812_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE0LD_1RF0RG_0LE1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF---_1LG0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF---_1RG0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12812_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12812_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF1LG_1LC0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF1RG_1RC0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12812_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LC_1LC1LG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RC_1RC1RG_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
