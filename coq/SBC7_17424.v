(* SBC7_17424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17424_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1RE1LF_1LB1LD_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1LE1RF_1RB1RD_0LG---_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17424_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_1RE0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_1LE0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17424_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_0LE0LG_1LF0LE_1RB0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_0RE0RG_1RF0RE_1LB0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17424_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_1RE0LB_0RA0RA_1RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RD0RC_1LE0RB_0LA0LA_1LG---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17424_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD1LB_0LE0LC_1LF1LC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LD1RB_0RE0RC_1RF1RC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17424_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD1LD_0LE0LC_1LF1LC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LD1RD_0RE0RC_1RF1RC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17424_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1LD_0LE0LB_1LF0LE_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1LB1RD_0RE0RB_1RF0RE_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17424_07 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RF0LD_1LE0LC_1RC1LG_0RA---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LF0RD_1RE0RC_1LC1RG_0LA---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17424_08 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF0LD_0LE0RC_1LB0LE_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF0RD_0RE0LC_1RB0RE_---1LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_17424_09 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LG_1RF0LE_1LC1LE_1RF0RA_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RG_1LF0RE_1RC1RE_1LF0LA_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17424_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1LE_1RE0LF_1LD0LG_1LE---_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1RE_1LE0RF_1RD0RG_1RE---_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17424_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1LE_1RE0LF_1LD0LG_1LE---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1RE_1LE0RF_1RD0RG_1RE---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17424_12 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LE_1LC1RF_1LF0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RE_1RC1LF_1RF0LG_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17424_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17424_14 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0RA_0LE0LB_1RB0LB_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD0LA_0RE0RB_1LB0RB_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.
